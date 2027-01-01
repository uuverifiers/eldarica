/**
 * Copyright (c) 2011-2026 Philipp Ruemmer and Pavle Subotic.
 * All rights reserved.
 * 
 * Redistribution and use in source and binary forms, with or without
 * modification, are permitted provided that the following conditions are met:
 * 
 * * Redistributions of source code must retain the above copyright notice, this
 *   list of conditions and the following disclaimer.
 * 
 * * Redistributions in binary form must reproduce the above copyright notice,
 *   this list of conditions and the following disclaimer in the documentation
 *   and/or other materials provided with the distribution.
 * 
 * * Neither the name of the authors nor the names of their
 *   contributors may be used to endorse or promote products derived from
 *   this software without specific prior written permission.
 * 
 * THIS SOFTWARE IS PROVIDED BY THE COPYRIGHT HOLDERS AND CONTRIBUTORS "AS IS"
 * AND ANY EXPRESS OR IMPLIED WARRANTIES, INCLUDING, BUT NOT LIMITED TO, THE
 * IMPLIED WARRANTIES OF MERCHANTABILITY AND FITNESS FOR A PARTICULAR PURPOSE ARE
 * DISCLAIMED. IN NO EVENT SHALL THE COPYRIGHT HOLDER OR CONTRIBUTORS BE LIABLE
 * FOR ANY DIRECT, INDIRECT, INCIDENTAL, SPECIAL, EXEMPLARY, OR CONSEQUENTIAL
 * DAMAGES (INCLUDING, BUT NOT LIMITED TO, PROCUREMENT OF SUBSTITUTE GOODS OR
 * SERVICES; LOSS OF USE, DATA, OR PROFITS; OR BUSINESS INTERRUPTION) HOWEVER
 * CAUSED AND ON ANY THEORY OF LIABILITY, WHETHER IN CONTRACT, STRICT LIABILITY,
 * OR TORT (INCLUDING NEGLIGENCE OR OTHERWISE) ARISING IN ANY WAY OUT OF THE USE
 * OF THIS SOFTWARE, EVEN IF ADVISED OF THE POSSIBILITY OF SUCH DAMAGE.
 */

package lazabs.horn.predgen

import lazabs.horn.abstractions.{AbsLattice, TermSubsetLattice, ProductLattice,
                                 TermExtendingLattice, BitSetLattice,
                                 MUXSearcher,
                                 TermIneqLattice, PredicateLattice,
                                 AbstractionRecord, AbstractionLattice}
import AbstractionRecord.AbstractionMap

import lattopt.algorithms.{Algorithms, AnytimeResult, SearchTimeout}
import lattopt.util.SeededRandomDataSource

import ap.basetypes.IdealInt
import ap.basetypes.{Tree, Leaf}
import ap.parser._
import ap.theories.TheoryCollector
import ap.terfor.{ConstantTerm, TermOrder, TerForConvenience, Term, OneTerm, Formula}
import ap.terfor.conjunctions.{Conjunction, ReduceWithConjunction}
import ap.terfor.preds.{Predicate, Atom}
import ap.terfor.equations.ReduceWithEqs
import ap.terfor.substitutions.{ConstantSubst, VariableSubst}
import ap.proof.{ModelSearchProver, QuantifierElimProver}
import ap.util.{Timeout, Seqs, OpCounters}

import lazabs.horn.Util._
import PredicateGenerator.{AndOrNode, AndNode, OrNode}
import lazabs.horn.bottomup.{NormClause, RelationSymbol, HornClauses}

import scala.collection.mutable.{HashMap => MHashMap, HashSet => MHashSet,
                                 LinkedHashMap, LinkedHashSet, ArrayBuffer}
import ap.SimpleAPI
import SimpleAPI.{ProverStatus, TimeoutException}


object TemplateInterpolator {

  import lazabs.horn.bottomup.HornPredAbs._
  import TerForConvenience._
  import PredicateGenerator.{ClauseDag, PredicateMap, Counterexample}

  type ClauseTree        = Tree[Either[NormClause, RelationSymbol]]
  type VocabularyTree    = Tree[Seq[ConstantTerm]]
  type ConstraintTrees   = Seq[(Tree[Conjunction], TermOrder)]
  type ConstraintRecord  = (VocabularyTree, ConstraintTrees)
  type Decompositions[L] = Seq[(List[Int], L)]
  type ADecompositions   = Decompositions[AbstractionLattice.ALattice]

  type PredGen           = ClauseDag => Either[PredicateMap, Counterexample]

  val maxDecompositionNum= 10
  val maxAbstractionNum  = 15

  object ExplorationResult extends Enumeration {
    val Timeout, Bottom, Normal = Value
  }  

  /**
   * Set up a predicate generated based on the provided abstraction map, which
   * assigns abstraction lattices to different points in the program/CHCs.
   * <code>timeout</code> is a wall-clock timeout in ms,
   * <code>counterTimeout</code> a timeout in terms of resource counters.
   */
  def abstractingPredGen(absMap         : AbstractionMap,
                         timeout        : Long,
                         counterTimeout : Long) : PredGen =
    abstractInterpolatingPredicateGen(
      x => createAbstractConstraintTreesGen(x, absMap, timeout, counterTimeout),
      true) _

  /**
   * Generic version of the abstracting predicate generator.
   */
  private[predgen]
    def abstractInterpolatingPredicateGen(
                constraintGen : ClauseTree => Option[ConstraintRecord],
                alwaysAddOrdinaryInterpolants : Boolean)
               (clauseDag : ClauseDag) : Either[PredicateMap, Counterexample] =
    DagInterpolator.cexGuidedExpansion(DagInterpolator.stripOrNodes(clauseDag)) match {
      case Left(partialTree) => {
        // let's try some abstraction ...
        val abstractPreds =
          constraintGen(partialTree) match {
            case Some((vocabularyTree, constraintTrees)) => {
                for ((constrTree, order) <- constraintTrees) yield {
                  DagInterpolator.callInterpolator(partialTree, constrTree,
                                                   vocabularyTree, order) match {
                    case Left(preds) => preds
                    case Right(_) => throw new UnsupportedOperationException
                  }
                }
            }
            case None =>
              List()
          }

        val allPreds =
          if (alwaysAddOrdinaryInterpolants || abstractPreds.isEmpty) {
            // also compute normal interpolants
            val Left(basicPreds) = DagInterpolator.partialPredicateGen(partialTree, false)
            basicPreds :: abstractPreds.toList
          } else {
            abstractPreds
          }

        val allPredMaps = allPreds map (_.toMap)

        val allRelSyms = new LinkedHashSet[Predicate]
        for (m <- allPreds)
          for ((p, _) <- m)
            allRelSyms += p

        Left(for (p <- allRelSyms.toSeq) yield (
               p, (for (m <- allPredMaps;
                        c <- m.getOrElse(p, Seq())) yield c).distinct))
      }
      case Right(cex) =>
        Right(cex)
    }

  //////////////////////////////////////////////////////////////////////////////

  /**
   * Given a counterexample and a set of possible templates for abstraction,
   * search for appropriate weakenings of the constraints that lead to better
   * interpolants.
   */
  private def createAbstractConstraintTreesGen(clauseTree     : ClauseTree,
                                               absMap         : AbstractionMap,
                                               timeout        : Long,
                                               counterTimeout : Long)
                                             : Option[ConstraintRecord] = {
    val decompositions =
      (new DecompositionBuilder(clauseTree, absMap)).decompositions
    if (decompositions.isEmpty) {
      None
    } else {
      if (lazabs.GlobalParameters.get.log) {
        println
        print("Searching for interpolation abstractions ... ")
      }
      Some(exploreALattice(clauseTree, decompositions, timeout, counterTimeout)._1)
    }
  }

  //////////////////////////////////////////////////////////////////////////////

  def exploreLattice(clauseTree     : ClauseTree,
                     decompositions : Decompositions[AbsLattice],
                     timeout        : Long = Long.MaxValue,
                     counterTimeout : Long = Long.MaxValue)
                   : (ConstraintRecord, ExplorationResult.Value) = {
    val explorer = new AbsLatticeExplorer(clauseTree, decompositions)
    explorer.explore(timeout, counterTimeout)
  }

  def exploreALattice(clauseTree     : ClauseTree,
                      decompositions : ADecompositions,
                      timeout        : Long = Long.MaxValue,
                      counterTimeout : Long = Long.MaxValue)
                   : (ConstraintRecord, ExplorationResult.Value) = {
    val explorer = new LattOptLatticeExplorer(clauseTree, decompositions)
    explorer.explore(timeout, counterTimeout)
  }

  //////////////////////////////////////////////////////////////////////////////

  /**
   * Generic class for exploring abstraction lattices.
   */
  abstract class LatticeExplorer[L](clauseTree     : ClauseTree,
                                    decompositions : Decompositions[L]) {
    type VocabularyTree = Tree[Either[Seq[ConstantTerm],
                                      (Seq[ConstantTerm],
                                       Seq[ConstantTerm],
                                       Seq[ConstantTerm])]]

    val (decompositionPoints, relAbstractions) = decompositions.unzip

    def genVocabularyTree()(implicit prover : SimpleAPI) = {
      import prover._

      var symNum = 0
      val decPointVocabulary =
        new MHashMap[List[Int], (Seq[ConstantTerm], Seq[ConstantTerm], Seq[ConstantTerm])]

      def vocHelp(path : List[Int], t : ClauseTree) : VocabularyTree = {
        val Tree(c, children) = t
        val vocSyms = c match {
          case Left(NormClause(_, _, (rs, _))) if (decompositionPoints contains path) => {
            // Need three copies of the symbols
            val N = rs.arity
            val voc =
              (createConstantsRaw(rs.name + "_" + symNum + "_a_", 0 until N),
               createConstantsRaw(rs.name + "_" + symNum + "_",   0 until N),
               createConstantsRaw(rs.name + "_" + symNum + "_b_", 0 until N))
            decPointVocabulary.put(path, voc)
            Right(voc)
          }
          case Left(NormClause(_, _, (rs, _))) =>
            Left(createConstantsRaw(rs.name + "_" + symNum + "_", 0 until rs.arity))
          case Right(rs) =>
            Left(createConstantsRaw(rs.name + "_" + symNum + "_", 0 until rs.arity))
        }
        symNum = symNum + 1
        Tree(vocSyms,
            for ((c, i) <- children.zipWithIndex) yield vocHelp(i :: path, c))
      }
      
      val t = vocHelp(List(), clauseTree)
      (t, decPointVocabulary.toMap)
    }

    def genConstraintTree(vocabularyTree : VocabularyTree)
                         (implicit prover : SimpleAPI) = {
      import prover._
      val coll = new TheoryCollector
      val tree =
        for (p <- clauseTree zip vocabularyTree.subtrees;
              (maybeClause, Tree(rsSyms, subVocTrees)) = p) yield
          maybeClause match {
            case Left(clause) => {
              val newLocalSyms =
                createConstantsRaw("local", 0 until clause.localSymbols.size)
              val newHeadSyms = rsSyms match {
                case Left(syms) => syms
                case Right((_, _, syms)) => syms
              }
              val newBodySymbols = for (Tree(syms, _) <- subVocTrees) yield syms match {
                case Left(syms) => syms
                case Right((syms, _, _)) => syms
              }

              clause collectTheories coll
              addTheories(coll.newTheories)
              coll.reset

              val constraint = clause.substituteSyms(newLocalSyms, newHeadSyms, newBodySymbols)(order)
              addAssertion(constraint)
              constraint
            }
            case Right(_) => Conjunction.TRUE
          }
        (tree, coll.theories)
      }

    def explore(timeout        : Long = Long.MaxValue,
                counterTimeout : Long = Long.MaxValue)
                               : (ConstraintRecord, ExplorationResult.Value)
  }

  //////////////////////////////////////////////////////////////////////////////

  class AbsLatticeExplorer(clauseTree     : ClauseTree,
                           decompositions : Decompositions[AbsLattice])
    extends LatticeExplorer[AbsLattice](clauseTree, decompositions) {

    def explore(timeout        : Long = Long.MaxValue,
                counterTimeout : Long = Long.MaxValue)
                               : (ConstraintRecord, ExplorationResult.Value) =
      SimpleAPI.withProver(enableAssert = lazabs.Main.assertions) { p =>
        implicit val prover = p
        import prover._

        val (vocabularyTree, decPointVocabulary) = genVocabularyTree()
        val (rawConstraintTree, theories) = genConstraintTree(vocabularyTree)

        // Construct the abstraction lattice

        val rawAbstraction = (for ((path, abs) <- decompositions) yield {
          val (_, x_const, _) = decPointVocabulary(path)
          abs.asInstanceOf[AbsLattice]
        }) reduceLeft (ProductLattice(_, _))

        val abstraction = rawAbstraction //.reducedLattice

        // Find minimal feasible abstractions

        //println("abstraction: ")
        //println(abstraction)

        val (xa_vocs, x_vocs, xb_vocs) = (for (path <- decompositionPoints) yield {
          val (xa_consts, x_consts, xb_consts) = decPointVocabulary(path)
          import IExpression._
          (xa_consts map (i(_)), x_consts map (i(_)), xb_consts map (i(_)))
        }).unzip3

        // We add the number of calls to the BitSetLattice.latticeOrder function,
        // which is a good measure for how much work has been done in
        // interpolant search.

        OpCounters.init
        def timeApproximation =
          counterTimeApproximation +
          OpCounters(BitSetLattice.BitSetLatticeLTEQ) / 1000l

        val startCount = timeApproximation
        val startTime = System.currentTimeMillis

        val timeoutChecker =
          () => (timeApproximation - startCount > counterTimeout) ||
                (System.currentTimeMillis - startTime > timeout)

        val feasibleAbstractions =
          abstraction.lSearch(obj => scope {
          Timeout.unfinished {
            for (a <- abstraction.asRelation(obj, xa_vocs, xb_vocs))
              !! (a)
            checkSat(false)
            while (getStatus(5) == ProverStatus.Running) {
              Timeout.check
            }
            // For determinism, we need to check for timeouts one last time.
            Timeout.check
            ??? == ProverStatus.Unsat 
          } {
            case x : Any => {
              stop
              x
            }
          }
        },
        timeoutChecker
        ).toList

        val endCount = timeApproximation
        val endTime = System.currentTimeMillis

        if (lazabs.GlobalParameters.get.log) {
          println(s"(${endTime - startTime}ms, ${endCount - startCount}ops)")
        }

        // Demo of printing costs
        //val costs = for(f <- feasibleAbstractions) yield {
        //  val c = abstraction.getObjectCost(f)
        //  println("Cost: " + f + " -> " + c)
        //}

        // build the constraint tree for the discovered feasible abstractions
        // (this has to be generalised when simultaneously applying abstractions
        // at multiple points)

        // NOTE: Added a filter of to use costs, remove if not using costs
        val constraintTrees = for (obj <- feasibleAbstractions) yield {
          val rels = abstraction.asRelation(obj, xa_vocs, x_vocs, xb_vocs)

          val relMap =
            (for ((path, (lr, rr)) <- decompositionPoints.iterator zip rels.iterator) yield {
              (decPointVocabulary(path)._2.head,
                (!asConjunction(~lr), !asConjunction(~rr)))
            }).toMap

          val relTree = for (v <- vocabularyTree) yield v match {
            case Left(_) => (Conjunction.TRUE, Conjunction.TRUE)
            case Right((_, Seq(x, _*), _)) => relMap(x)
          }

          for (p <- rawConstraintTree zip relTree.subtrees;
              (rawConstraint, Tree((_, headRel), subRelTrees)) = p) yield {
            implicit val o = order
            val bodyRels = for (Tree((leftRel, _), _) <- subRelTrees) yield 
              leftRel
            conj(List(rawConstraint, headRel) ++ bodyRels)
          }
        }

        ((for (t <- vocabularyTree) yield t match {
          case Left(x) => x
          case Right((_, x, _)) => x
        },
        for (ct <- constraintTrees) yield (ct, order)),
        feasibleAbstractions match {
          case List(x) if (x == abstraction.bottom) => ExplorationResult.Bottom
          case List()                               => ExplorationResult.Timeout
          case _                                    => ExplorationResult.Normal
        })
      }
  }

  //////////////////////////////////////////////////////////////////////////////

  class LattOptLatticeExplorer(clauseTree     : ClauseTree,
                               decompositions : ADecompositions,
                               timeout        : Long = Long.MaxValue,
                               counterTimeout : Long = Long.MaxValue)
    extends LatticeExplorer[AbstractionLattice.ALattice](
                            clauseTree, decompositions) {

    def explore(timeout        : Long = Long.MaxValue,
                counterTimeout : Long = Long.MaxValue)
                               : (ConstraintRecord, ExplorationResult.Value) =
      SimpleAPI.withProver(enableAssert = lazabs.Main.assertions) { p =>
        implicit val prover = p
        import prover._
        import IExpression._

        implicit val dataSource = new SeededRandomDataSource(123)

        val (vocabularyTree, decPointVocabulary) = genVocabularyTree()
        val (rawConstraintTree, theories) = genConstraintTree(vocabularyTree)

        val baseLattice = AbstractionLattice.concat(decompositions.unzip._2)

        val (xa_vocs, x_vocs, xb_vocs) =
          (for (path <- decompositionPoints) yield {
            val (xa, x, xb) = decPointVocabulary(path)
            (xa.map(i(_)).toList, x.map(i(_)).toList, xb.map(i(_)).toList)
          }).unzip3

        val startCount = counterTimeApproximation
        val startTime = System.currentTimeMillis

        val timeoutChecker =
          () => (counterTimeApproximation - startCount > counterTimeout) ||
                (System.currentTimeMillis - startTime > timeout)

        val filteredLattice =
          baseLattice.cachedFilter {
            candidates => scope {
              !! (and(candidates.instantiate(xa_vocs, xb_vocs)))
              checkSat(false)
              while (getStatus(5) == ProverStatus.Running) {
                if (timeoutChecker()) {
                  stop
                  throw new SearchTimeout
                }
              }
              // For determinism, we need to check for timeouts one last time.
              if (timeoutChecker())
                throw new SearchTimeout
              ??? == ProverStatus.Unsat 
            }
          }

        val AnytimeResult(feasibleAbstractionsSet, complete) =
          Algorithms.anytimeOptimalFeasibleObjects(
            filteredLattice)(filteredLattice.bottom, timeoutChecker)
        val feasibleAbstractions =
          feasibleAbstractionsSet.toSeq.sortBy(_.toString)
                                 .take(maxAbstractionNum)

        val endCount = counterTimeApproximation
        val endTime = System.currentTimeMillis

        if (lazabs.GlobalParameters.get.log) {
          println(s"(${endTime - startTime}ms, ${endCount - startCount}ops)")
          for (obj <- feasibleAbstractions)
            println(filteredLattice.getLabel(obj))
        }

        // build the constraint tree for the discovered feasible abstractions
        // (this has to be generalised when simultaneously applying abstractions
        // at multiple points)

        // NOTE: Added a filter of to use costs, remove if not using costs
        // TODO: ensure deterministic order of the solutions
        val constraintTrees = for (obj <- feasibleAbstractions.toSeq) yield {
          val rels =
            filteredLattice.getLabel(obj).instantiate(xa_vocs, x_vocs, xb_vocs)

          val relMap =
            (for ((path, (lr, rr)) <-
                    decompositionPoints.iterator zip rels.iterator) yield {
              (decPointVocabulary(path)._2.head,
                (!asConjunction(~lr), !asConjunction(~rr)))
            }).toMap

          val relTree = for (v <- vocabularyTree) yield v match {
            case Left(_) => (Conjunction.TRUE, Conjunction.TRUE)
            case Right((_, Seq(x, _*), _)) => relMap(x)
          }

          for (p <- rawConstraintTree zip relTree.subtrees;
               (rawConstraint, Tree((_, headRel), subRelTrees)) = p) yield {
            implicit val o = order
            val bodyRels = for (Tree((leftRel, _), _) <- subRelTrees) yield 
              leftRel
            conj(List(rawConstraint, headRel) ++ bodyRels)
          }
        }

        val vocabularyTree2 =
          for (t <- vocabularyTree) yield t match {
            case Left(x) => x
            case Right((_, x, _)) => x
          }
        val constraintTrees2 =
          for (ct <- constraintTrees) yield (ct, order)
        val constraintRecord =
          (vocabularyTree2, constraintTrees2)
        val result =
          feasibleAbstractions match {
            case Seq(x) if (x == filteredLattice.top) =>
              ExplorationResult.Bottom
            case _ =>
              ExplorationResult.Normal
            // Result Timeout will never occur, since there is always some
            // sub-optimal solution to report
          }

        (constraintRecord, result)
      }
  }

  //////////////////////////////////////////////////////////////////////////////

  /**
   * Determine the points in a counterexample in which interpolation abstraction
   * should be applied.
   */
  private class DecompositionBuilder(clauseTree     : ClauseTree,
                                     absMap         : AbstractionMap) {

    def firstOccurrences(path : List[Int],
                         ids  : Set[RelationSymbol],
                         t    : ClauseTree)
                              : ADecompositions = t match {

      case Tree(Left(NormClause(constr, body, (rel, _))), children) => {
        val subres =
          for ((c, i) <- children.zipWithIndex; 
               res <- firstOccurrences(i :: path, ids + rel,  c)) yield res

        if ( /* !ids.contains(rel) && */ rel.arity > 0) {
          //println("!!!!!!!!!!!!!!!!rel is " + rel)
          //println("ids is " + ids)

          //println("adding rel" + rel)
          //println("new ids id " + rel::ids)

          absMap.get(rel.pred) match {
            case Some(r) => List((path, r.lattice)) ++ subres
            case None => subres
          }
        } else {
          subres
        }
      }
      case Tree(_, children) =>
        Seq() 
    }

    def firstN(stepsLeft : Int,
               path      : List[Int],
               t         : ClauseTree)
                         : ADecompositions =
      if (stepsLeft == 0)
        List()
      else t match {
        case Tree(Left(NormClause(constr, body, (rel, _))), children) => {
          val subres = for ((c, i) <- children.zipWithIndex; 
                            res <- firstN(stepsLeft - 1, i :: path, c)) yield res
          (absMap get rel.pred) match {
            case Some(r) => List((path, r.lattice)) ++ subres
            case _ => subres
          }
        }
        case _ =>
          List()
      }

   def lastOccurrences(path : List[Int],
                       t    : ClauseTree)
                            : (ADecompositions, Set[RelationSymbol]) = t match {
      case Tree(Left(NormClause(constr, body, (rel, _))), children) => {
        val (subpaths, subsets) =
          (for ((c, i) <- children.zipWithIndex)
                yield lastOccurrences(i :: path, c)).unzip
        val flatSubpaths = for (s <- subpaths; p <- s) yield p
        val subOccurrences = (for (s <- subsets; rs <- s) yield rs).toSet
        (absMap get rel.pred) match {
          case Some(r) if (!(subOccurrences contains rel)) =>
            (List((path, r.lattice)) ++ flatSubpaths, subOccurrences + rel)
          case _ =>
            (flatSubpaths, subOccurrences)
        }
      }
      case Tree(_, children) =>
        (List(), Set())
    }

    def getLongestPath(path : List[Int],
                       t    : ClauseTree)
                            : ADecompositions = t match {
      case Tree(Left(NormClause(constr, body, (rel, _))), children) => {
        val subres = for ((c, i) <- children.zipWithIndex)
                     yield getLongestPath(i :: path, c)
        val maxSubPath : ADecompositions =
          if (subres.isEmpty) List() else (subres maxBy { x => x.size })
        (absMap get rel.pred) match {
          case Some(r) => List((path, r.lattice)) ++ maxSubPath
          case None => maxSubPath
        }
      }
      case _ =>
        List()
    }

    def getLeafPaths(path : List[Int],
                     t    : ClauseTree)
                          : ADecompositions = t match {
      case Tree(Left(NormClause(constr, body, (rel, _))), children) => {
        val subres = for ((c, i) <- children.zipWithIndex; 
                          res <- getLeafPaths(i :: path, c)) yield res
        (absMap get rel.pred) match {
          case Some(r) if (subres.size < 3) => List((path, r.lattice)) ++ subres
          case _ => subres
        }
      }
      case _ =>
        List()
    }

    def getKthLoopHeadOccurrences(path : List[Int],
                                  t    : ClauseTree)
                                       : (ADecompositions, List[Int]) = {
      val loopHeadSeq = absMap.keys.toList

      t match {
        case Tree(Left(NormClause(constr, body, (rel, _))), children) => {
          val subres = for ((c, i) <- children.zipWithIndex)
                       yield getKthLoopHeadOccurrences(i :: path, c)
          val (subres1, subres2) = subres.unzip
          val subAbstractions = subres1.flatten
          val newLoopHeadCounts =
            (for ((loopHead, i) <- loopHeadSeq.iterator.zipWithIndex) yield {
              if (!(absMap(loopHead).loopBody contains rel.pred)) {
                0
              } else {
                val submax =
                  (0 /: (for (l <- subres2.iterator) yield l(i))) (_ max _)
                if (loopHead == rel.pred)
                  submax + 1
                else
                  submax
              }
            }).toList

          val newAbstractions =
            (for ((loopHead, cnt) <- loopHeadSeq.iterator zip newLoopHeadCounts.iterator;
                  if (loopHead == rel.pred &&
                      cnt >= absMap(loopHead).loopIterationAbstractionThreshold))
              yield (path, absMap(loopHead).lattice)).toList ::: subAbstractions

          (newAbstractions, newLoopHeadCounts)
        }
        case _ =>
          (List(), for (_ <- loopHeadSeq) yield 0)
      }
    }

//    clauseTree.prettyPrint
//    println("path is " + pathInfo)

    val decompositions : ADecompositions =
      getKthLoopHeadOccurrences(List(), clauseTree)._1.sortBy(p => p._1.size)
                                                   .take(maxDecompositionNum)
//      firstOccurrences(List(), Set(), clauseTree).take(maxProdSize)
//      lastOccurrences(List(), clauseTree)._1.take(maxProdSize)
//      firstN(5, List(), clauseTree).take(maxProdSize)
//      (firstN(3, List(), clauseTree).take(maxProdSize / 2) ++
//       getLeafPaths(List(), clauseTree).take(maxProdSize / 2)).toMap.toList
  }

}
