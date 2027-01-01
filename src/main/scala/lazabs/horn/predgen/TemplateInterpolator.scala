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
                                 AbstractionRecord}
import AbstractionRecord.AbstractionMap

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

/*
  type ClauseDag      = Dag[AndOrNode[NormClause, Unit]]
  type PredicateMap   = Seq[(Predicate, Seq[Conjunction])]
  type Counterexample = Dag[(IAtom, NormClause)]
*/

  type ClauseTree       = Tree[Either[NormClause, RelationSymbol]]
  type VocabularyTree   = Tree[Seq[ConstantTerm]]
  type ConstraintTree   = Seq[(Tree[Conjunction], TermOrder)]
  type ConstraintRecord = (VocabularyTree, ConstraintTree)

  type PredGen          = ClauseDag => Either[PredicateMap, Counterexample]

  object ExplorationResult extends Enumeration {
    val Timeout, Bottom, Normal = Value
  }  

  def abstractingPredGen(absMap         : AbstractionMap,
                         timeout        : Long,
                         counterTimeout : Long) : PredGen =
    abstractInterpolatingPredicateGen(
      x => createAbstractConstraintTreesGen(x, absMap, timeout, counterTimeout),
      true) _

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

  def exploreLattice(clauseTree     : ClauseTree,
                     decompositions : Seq[(List[Int], AbsLattice)],
                     timeout        : Long = Long.MaxValue,
                     counterTimeout : Long = Long.MaxValue)
                   : (ConstraintRecord, ExplorationResult.Value) =
    SimpleAPI.withProver(enableAssert = lazabs.Main.assertions) { p =>
      import p._

      val coll = new TheoryCollector

      val (decompositionPoints, relAbstractions) = decompositions.unzip
 
      val decPointVocabulary =
        new MHashMap[List[Int], (Seq[ConstantTerm], Seq[ConstantTerm], Seq[ConstantTerm])]

      val vocabularyTree = {
        var symNum = 0

        def vocHelp(path : List[Int],
                    t : ClauseTree)
                   : Tree[Either[Seq[ConstantTerm],
                                 (Seq[ConstantTerm], Seq[ConstantTerm], Seq[ConstantTerm])]] = {
        val Tree(c, children) = t
        val vocSyms = c match {
            case Left(NormClause(_, _, (rs, _))) if (decompositionPoints contains path) => {
              // Need three copies of the symbols
              val voc = (createConstantsRaw(rs.name + "_" + symNum + "_a_", 0 until rs.arity),
                         createConstantsRaw(rs.name + "_" + symNum + "_", 0 until rs.arity),
                         createConstantsRaw(rs.name + "_" + symNum + "_b_", 0 until rs.arity))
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
        vocHelp(List(), clauseTree)
      }
    
      val rawConstraintTree =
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

  private class LatticeBuilder(clauseTree     : ClauseTree,
                               absMap         : AbstractionMap,
                               timeout        : Long,
                               counterTimeout : Long) {

    def firstOccurrences(path : List[Int],
                         ids  : Set[RelationSymbol],
                         t    : ClauseTree)
                       : Seq[(List[Int], AbsLattice)] = t match {

      case Tree(Left(NormClause(constr, body, (rel, _))), children) => {
        val subres = for ((c, i) <- children.zipWithIndex; 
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

  }

  //////////////////////////////////////////////////////////////////////////////

  private def createAbstractConstraintTreesGen(clauseTree     : ClauseTree,
                                               absMap         : AbstractionMap,
                                               timeout        : Long,
                                               counterTimeout : Long)
                                             : Option[ConstraintRecord] = {

/*    (for (c <- clauseTree) yield c match {
      case Left(NormClause(_, _, (rel, _))) => rel.pred.name
      case _ => "X"
    }).prettyPrint */

    def firstOccurrences(path : List[Int],
                         ids  : Set[RelationSymbol],
                         t    : ClauseTree)
                       : Seq[(List[Int], AbsLattice)] = t match {

      case Tree(Left(NormClause(constr, body, (rel, _))), children) => {
        val subres = for ((c, i) <- children.zipWithIndex; 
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
               path : List[Int],
               t : ClauseTree)
              : List[(List[Int], AbsLattice)] =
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
                        t : ClauseTree)
                       : (List[(List[Int], AbsLattice)], Set[RelationSymbol]) = t match {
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
                       t : ClauseTree)
                      : List[(List[Int], AbsLattice)] = t match {
      case Tree(Left(NormClause(constr, body, (rel, _))), children) => {
        val subres = for ((c, i) <- children.zipWithIndex)
                     yield getLongestPath(i :: path, c)
        val maxSubPath : List[(List[Int], AbsLattice)] =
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
                     t : ClauseTree)
                    : List[(List[Int], AbsLattice)] = t match {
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

    val loopHeadSeq = absMap.keys.toList

    def getKthLoopHeadOccurrences(
             path : List[Int],
             t : ClauseTree)
           : (Seq[(List[Int], AbsLattice)], List[Int]) = t match {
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
               val submax = (0 /: (for (l <- subres2.iterator) yield l(i))) (_ max _)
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

    ////////////////////////////////////////////////////////////////////////////

    val maxProdSize = 10

//    clauseTree.prettyPrint
//    println("path is " + pathInfo)

    val decompositions =
      getKthLoopHeadOccurrences(List(), clauseTree)._1.sortBy(p => p._1.size).take(maxProdSize)
//      firstOccurrences(List(), Set(), clauseTree).take(maxProdSize)
//      lastOccurrences(List(), clauseTree)._1.take(maxProdSize)
//      firstN(5, List(), clauseTree).take(maxProdSize)
//      (firstN(3, List(), clauseTree).take(maxProdSize / 2) ++
//       getLeafPaths(List(), clauseTree).take(maxProdSize / 2)).toMap.toList

    if (decompositions.isEmpty)
      return None

    if (lazabs.GlobalParameters.get.log) {
      println
      print("Searching for interpolation abstractions ... ")
    }

    Some(exploreLattice(clauseTree, decompositions, timeout, counterTimeout)._1)
  }

}
