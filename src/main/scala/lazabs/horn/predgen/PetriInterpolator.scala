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

/**
 * Template-based interpolation tailored to analysis of Petri nets.
 */
object PetriInterpolator {

  import TerForConvenience._
  import TemplateInterpolator.{ExplorationResult, VocabularyTree, ConstraintTree,
                               ClauseTree, ConstraintRecord}

  def interpolatingPredicateGenCEXAbsPetri(allActions : Seq[List[Int]],
                                           accelerateSingleActions : Boolean,
                                           accelerateIncreasingCycles : Boolean,
                                           globalOrthogonalSpace : Boolean) = {
    // Possibly check the orthogonal space of all actions

    val assertionTerms =
    if (globalOrthogonalSpace)
      SimpleAPI.withProver(enableAssert = lazabs.Main.assertions) { p =>
        import p._
        import IExpression._

        print("Computing orthogonal space of all actions ... ")
  
        val assertionTerms = new LinkedHashSet[(List[IdealInt], Int)]
  
        val consts = createConstants(allActions.head.size).toList
        !! (!and(for (c <- consts) yield (c === 0)))
  
        scope {
          for (vec <- allActions)
            !! (consts *:* (vec map (i(_))) === 0)
  
          while (??? == ProverStatus.Sat) {
            val coeffs = for (c <- consts) yield eval(c)
  
            assertionTerms +=
              ((coeffs.toList, 1),
               (for (c <- coeffs.toList) yield -c, 1))
  
            !! (consts *:* (coeffs map (i(_))) === 0)
          }
        }
  
        if (assertionTerms.isEmpty)
          println("empty")
        else
          println("" + (assertionTerms.size / 2) + " dimensions")
  
          // fill up with orthogonal terms, to ensure existence of
          // feasible abstractions

          def isInv(coeffs : List[IdealInt]) =
            !(allActions exists {
                vec => (for ((c, v) <- coeffs.iterator zip vec.iterator)
                        yield (c * v)).sum > 0
              })

          for ((termVector, _) <- assertionTerms)
            !! (consts *:* (termVector map (i(_))) === 0)
  
          while (??? == ProverStatus.Sat) {
            val coeffs = for (c <- consts) yield eval(c)
            val negCoeffs = for (c <- coeffs) yield -c

            assertionTerms +=
              ((coeffs, if (isInv(coeffs)) 2 else 5),
               (negCoeffs, if (isInv(negCoeffs)) 2 else 5))
    
            !! (consts *:* (coeffs map (i(_))) === 0)
          }

          assertionTerms.toList

      }
    else
      null

    TemplateInterpolator.abstractInterpolatingPredicateGen(
      createAbstractConstraintTreesPetri(assertionTerms,
                                         accelerateSingleActions,
                                         accelerateIncreasingCycles,
                                         _),
      false) _
  }

  //////////////////////////////////////////////////////////////////////////////

  var petriAbstractionNum = 10
  val PetriAbstractionNumUpper = 15
  val PetriAbstractionNumLower = 3

  private def createAbstractConstraintTreesPetri(
                globalTemplateTerms : List[(List[IdealInt], Int)],
                accelerateSingleActions : Boolean,
                accelerateIncreasingCycles : Boolean,
                clauseTree : ClauseTree
              ) : Option[ConstraintRecord] = {

/*    (for (c <- clauseTree) yield c match {
      case Left(NormClause(_, _, (rel, _))) => rel.pred.name
      case _ => "X"
    }).prettyPrint */

    // counterexample should be linear
    assert(clauseTree.subtrees.iterator forall {
             case Tree(_, children) => children.size <= 1 })

    ////////////////////////////////////////////////////////////////////////////

    type Action = (Predicate, Seq[IdealInt], Predicate)

    val actions : List[Action] =
      (for (Left(c@NormClause(constraint, Seq((preRS, _)), (postRS, _))) <-
              clauseTree.iterator;
            if (postRS.pred != HornClauses.FALSE)) yield {
         implicit val order = c.order

         val reducer = ReduceWithEqs(constraint.arithConj.positiveEqs, order)
         val diffs = for ((a, b) <- c.headSyms zip c.bodySyms.head) yield (a - b)
         val vector = for (t <- diffs) yield {
           val r = reducer(t)
           assert(r.constants.isEmpty)
           r.constant
         }

         (preRS.pred, vector, postRS.pred)
       }).toList

    println
    for (((x, y, z), i) <- actions.iterator.zipWithIndex)
      println("" + i + ":\t" + x + " -> (" +
              ((for (v <- y.iterator) yield
                (if (v.signum < 0) ("" + v) else (" " + v))) mkString ", ") +
              ") -> " + z)

    val firstPred =
      (for (Left(NormClause(_, Seq((preRS, _)), _)) <- clauseTree.iterator)
       yield preRS.pred).toSeq.last

    val predicates =
      (for ((a, _, b) <- actions; x <- List(a, b)) yield x).distinct

    ////////////////////////////////////////////////////////////////////////////
    // Determine all minimal cycles occurring on the trace
    
    val minimalCycles = new ArrayBuffer[(List[Int], Int)]
    val decompositionTerms =
      new MHashMap[Action, LinkedHashSet[(List[IdealInt], Int)]]
    val decompositionFormulas =
      new MHashMap[Action, LinkedHashSet[(IFormula, Int)]]

    SimpleAPI.withProver(enableAssert = lazabs.Main.assertions) { p =>
    import p._
    import IExpression._

    if (accelerateIncreasingCycles) try { withTimeout(1000) {
      print("Computing cycles ... ")

      val uniqueActions = actions.distinct
      val multiplicity = createConstants(uniqueActions.size)

      !! (multiplicity >= 0)

      val sums = Array.fill(firstPred.arity + predicates.size)(i(0))

      for (((pre, vec, post), actionNum) <- uniqueActions.iterator.zipWithIndex) {
        val mult = multiplicity(actionNum)

        for ((c, i) <- vec.iterator.zipWithIndex; if (!c.isZero))
          sums(i) = sums(i) + (c * mult)

        if (pre != post) {
          val preInd = firstPred.arity + (predicates indexOf pre)
          val postInd = firstPred.arity + (predicates indexOf post)
          sums(preInd) = sums(preInd) - mult
          sums(postInd) = sums(postInd) + mult
        }
      }

      !! (and(for (t <- sums.iterator) yield (t >= 0)))
      !! (!(multiplicity <= 0))

      if (accelerateSingleActions)    {
        // if also single actions are accelerated,
        // don't select those here
        !! (and(for ((m, (p1, a, p2)) <- multiplicity.iterator zip uniqueActions.iterator;
                    if (p1 == p2 && !(a exists (_.signum < 0))))
               yield (m === 0)))
      }

      while (??? == ProverStatus.Sat) {
        var mults = for (m <- multiplicity) yield eval(m)

        def assertDecrease = {
          for ((m, v) <- multiplicity.iterator zip mults.iterator)
            !! (m <= v)
          !! (or(for ((m, v) <- multiplicity.iterator zip mults.iterator)
                 yield (m < v)))
        }

        // can this loop be minimised?
        scope {
          var cont = true
          while (cont) {
            cont = false

            assertDecrease

            if (??? == ProverStatus.Sat) {
              cont = true

              mults = for (m <- multiplicity) yield eval(m)
              assertDecrease
            }
          }
        }

        val enabledActions =
          (for ((v, act) <- mults.iterator zip uniqueActions.iterator;
                if (!v.isZero)) yield (actions indexOf act)).toList

        minimalCycles += ((enabledActions, 3))

        !! (or(for ((m, v) <- multiplicity.iterator zip mults.iterator)
               yield (m < v)))
      }

      println("done")
    }} catch {
      case TimeoutException => println("T/O")
    }

    ////////////////////////////////////////////////////////////////////////////
    // Accelerate the cycles

    reset
    println

      val consts = createConstants(firstPred.arity)
      !! (!and(for (c <- consts) yield (c === 0)))

      try { withTimeout(1000) {
      for ((cycle, cost) <- minimalCycles) scope {
        println("Accelerating cycle: " + cycle)

        val sums = (for (i <- 0 until firstPred.arity)
                    yield (for (j <- cycle.iterator)
                           yield actions(j)._2(i)).sum).toList
//        println(sums)

        !! (consts *:* (sums map (i(_))) === 0)

        for (actionNum <- cycle.iterator /* ;
             if (!(cycle contains (actionNum + 1))) */ ) scope {
          val act@(_, actionVector, _) = actions(actionNum)
          !! (consts *:* (actionVector map (i(_))) === 0)

          val otherVectors =
            (for (num <- cycle; if (num != actionNum)) yield actions(num)._2).distinct

          while (??? == ProverStatus.Sat) {
            // try to add as many orthogonality constraints as possible
            var levels = 0
            var remOtherVectors = otherVectors

            while (!remOtherVectors.isEmpty) {
              val vec :: remVectors = remOtherVectors

              push
              !! (consts *:* (vec map (i(_))) === 0)

              ??? match {
                case ProverStatus.Sat => levels = levels + 1
                case ProverStatus.Unsat => pop
              }

              remOtherVectors = remVectors
            }

            ???

            // extract a new orthogonal vector
            val coeffs = for (c <- consts) yield eval(c)
//            println("  " + coeffs)

            decompositionTerms.getOrElseUpdate(
              act, new LinkedHashSet[(List[IdealInt], Int)]) +=
                ((coeffs.toList, cost),
                 (for (c <- coeffs.toList) yield -c, cost))
            
            for (_ <- 0 until levels) pop
            !! (consts *:* (coeffs map (i(_))) === 0)
          }
        }
      }
      }} catch {
        case TimeoutException =>
          println("T/O")
      }

      //////////////////////////////////////////////////////////////////////////

      // fill up with orthogonal terms, to ensure existence of
      // feasible abstractions
      for ((act, terms) <- decompositionTerms.toList) scope {
        for ((termVector, _) <- terms)
          !! (consts *:* (termVector map (i(_))) === 0)
        
        while (??? == ProverStatus.Sat) {
          // extract a new orthogonal vector
          val coeffs = for (c <- consts) yield eval(c)
//          println("Complement: " + coeffs)
          
          decompositionTerms(act) +=
              ((coeffs.toList, 15),
               (for (c <- coeffs.toList) yield -c, 15))
            
          !! (consts *:* (coeffs map (i(_))) === 0)
        }
      }

      //////////////////////////////////////////////////////////////////////////

      // accelerate transitions that occur repeatedly

      if (accelerateSingleActions) {
      val accelerated = new MHashSet[Action]
      for (index <- 0 until (actions.size - 1);
           if (!(accelerated contains actions(index)) &&
               actions(index) == actions(index + 1))) scope {
          println("Accelerating transition: " + index)
          accelerated += actions(index)

          val a@(_, vector, _) = actions(index)

          decompositionTerms.getOrElseUpdate(
            a, new LinkedHashSet[(List[IdealInt], Int)])
          decompositionFormulas.getOrElseUpdate(
            a, new LinkedHashSet[(IFormula, Int)])

          !! (consts *:* (vector map (i(_))) === 0)
          
          while (??? == ProverStatus.Sat) {
            // extract a new orthogonal vector
            val coeffs = for (c <- consts) yield eval(c)
          
            decompositionTerms(a) +=
              ((coeffs.toList, 3),
               (for (c <- coeffs.toList) yield -c, 3))
            
            !! (consts *:* (coeffs map (i(_))) === 0)
          }

          decompositionTerms(a) ++=
            (for (j <- 0 until firstPred.arity; if (vector(j).signum > 0))
             yield (List.tabulate(firstPred.arity) {
                      case `j` => IdealInt.MINUS_ONE
                      case _ => IdealInt.ZERO
                    }, 3))

          decompositionFormulas(a) ++=
            (for (j <- 0 until firstPred.arity; if (vector(j).signum < 0))
             yield (v(j) < 0, 3))
        }
      }

    }

    ////////////////////////////////////////////////////////////////////////////
    // Check the globally orthogonal vectors

    val gradedGlobalTemplateTerms =
      if (globalTemplateTerms == null) {
        null
      } else {
        for ((coeffs, cost) <- globalTemplateTerms)
        yield (coeffs,
               if (actions exists {
                     case (_, vec, _) => (for ((c, v) <- coeffs.iterator zip vec.iterator)
                                          yield (c * v)).sum > 0
                   })
                 (cost + 10) else cost)
      }

    ////////////////////////////////////////////////////////////////////////////

    val decompositions = {
      import IExpression._

      val termLattices =
        decompositionTerms mapValues { termVectors =>
           val lowerTerms =
             for ((vector, cost) <- termVectors.toList) yield
               (sum(for ((c, i) <- vector.iterator.zipWithIndex;
                         if (!c.isZero)) yield (v(i) *** c)),
                cost)
           TermIneqLattice(lowerTerms)
        }

      val formulaLattices =
        decompositionFormulas.filterNot({ case (_, f) => f.isEmpty })
                             .mapValues { formulas =>
                                          PredicateLattice(formulas.toList) }

      val cycleDecompositions =
        (for (act <- (termLattices.keySet ++ formulaLattices.keySet).iterator;
              lattice = (termLattices get act, formulaLattices get act) match {
                case (Some(l1), Some(l2)) => ProductLattice(l1, l2, true)
                case (Some(l), None) => l
                case (None, Some(l)) => l
                case _ => { assert(false); null }
              };
              indexes = List(actions indexOf act, actions lastIndexOf act).distinct;
              j <- indexes.iterator)
         yield (List.fill(j + 1)(0), lattice)).toList

/*      val initialValueDecomposition =
        List(List.fill(actions.size + 1)(0) ->
             TermIneqLattice((for (j <- 0 until firstPred.arity;
                                   t <- List(v(j), -v(j))) yield (t -> 10)))) */

      val globalDecompositions =
        if (gradedGlobalTemplateTerms == null) {
          List()
        } else {
          val assertionLattice = {
               val lowerTerms =
                 for ((vector, cost) <- gradedGlobalTemplateTerms) yield
                   (sum(for ((c, i) <- vector.iterator.zipWithIndex;
                             if (!c.isZero)) yield (v(i) *** c)),
                    cost)
               TermIneqLattice(lowerTerms)
          }

          List((List(0), assertionLattice),
               (List.fill(actions.size + 1)(0), assertionLattice))
        }

//      cycleDecompositions ++ initialValueDecomposition

      (globalDecompositions ++ cycleDecompositions).toMap.toList sortBy (_._1.size) take petriAbstractionNum
    }

    println("" + decompositions.size + " decomposition points")
//    println(decompositions)

    ////////////////////////////////////////////////////////////////////////////

//    clauseTree.prettyPrint
//    println("path is " + pathInfo)

    if (decompositions.isEmpty)
      return None

    println
    println("Searching for interpolation abstractions ...")

    val (res, status) =
      TemplateInterpolator.exploreLattice(clauseTree, decompositions, 1000)

    status match {
      case ExplorationResult.Timeout
        if (petriAbstractionNum > PetriAbstractionNumLower) =>
          petriAbstractionNum = petriAbstractionNum - 1
      case ExplorationResult.Bottom
        if (petriAbstractionNum < PetriAbstractionNumUpper) =>
          petriAbstractionNum = petriAbstractionNum + 1
      case _ =>
          // nothing
    }

    Some(res)
  }

}