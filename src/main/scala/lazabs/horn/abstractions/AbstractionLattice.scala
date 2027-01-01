/**
 * Copyright (c) 2026 Philipp Ruemmer.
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

package lazabs.horn.abstractions

import ap.parser._

import lattopt.lattices.{PowerSetLattice, OptLattice,
                         ProductLattice => ProductL}

object AbstractionLattice {

  /**
   * Trait for the objects managed by abstraction lattices. Each node of an
   * abstraction lattice represents a vector of length <code>arity</code> of
   * relations, describing how interpolation queries should be weakened at the
   * interface points.
   */
  trait AbsCandidate {
    def arity : Int

    /**
     * Composed relations <code>R_A[xa, x]; R_B[x, xb]</code>.
     */ 
    def instantiate(xa : Seq[List[ITerm]],
                    xb : Seq[List[ITerm]]) : Seq[IFormula]

    /**
     * The relations <code>(R_A[xa, x], R_B[x, xb])</code> described by this
     * abstraction candidate, represented as formulas. By default, this is just
     * applying the binary <code>instantiate</code> twice.
     */ 
    def instantiate(xa : Seq[List[ITerm]],
                    x  : Seq[List[ITerm]], 
                    xb : Seq[List[ITerm]]) : Seq[(IFormula, IFormula)] =
      instantiate(xa, x) zip instantiate(x, xb)

    /**
     * Conjoin two candidates
     */
    def &(b : AbsCandidate) = {
      val a = this
      assert(a.arity == b.arity)

      new AbsCandidate {
        def arity = a.arity

        override def instantiate(xa : Seq[List[ITerm]],
                                 x  : Seq[List[ITerm]], 
                                 xb : Seq[List[ITerm]])
                                    : Seq[(IFormula, IFormula)] =
          (a.instantiate(xa, x, xb) zip b.instantiate(xa, x, xb)).map {
            case ((f1, f2), (g1, g2)) => (f1 &&& f2, g1 &&& g2) }

        def instantiate(xa : Seq[List[ITerm]],
                        xb : Seq[List[ITerm]]) : Seq[IFormula] =
          (a.instantiate(xa, xb) zip b.instantiate(xa, xb)).map {
            case (f, g) => f &&& g }

        override def toString =
          a.toString + ", " + b.toString
      }
    }

    /**
     * Concatenate two candidates.
     */
    def ++(b : AbsCandidate) = {
      val a = this
      val aN = a.arity

      new AbsCandidate {
        def arity = aN + b.arity

        override def instantiate(xa : Seq[List[ITerm]],
                                 x  : Seq[List[ITerm]], 
                                 xb : Seq[List[ITerm]])
                                    : Seq[(IFormula, IFormula)] =
          a.instantiate(xa.take(aN), x.take(aN), xb.take(aN)) ++
          b.instantiate(xa.drop(aN), x.drop(aN), xb.drop(aN))

        def instantiate(xa : Seq[List[ITerm]],
                        xb : Seq[List[ITerm]]) : Seq[IFormula] =
          a.instantiate(xa.take(aN), xb.take(aN)) ++
          b.instantiate(xa.drop(aN), xb.drop(aN))

        override def toString =
          a.toString + ", " + b.toString
      }
    }
  }

  /**
   * General type of optimization lattices.
   */
  type ALattice = OptLattice[AbsCandidate, Int]

  /**
   * Singleton lattices.
   */
  def isUnitLattice(l : ALattice) = l.bottom == l.top

  /**
   * Form the product of two lattices, conjoining the relations that are
   * described.
   */
  def conj(a : ALattice, b : ALattice) : ALattice =
    (a * b).mapScore { case (x, y) => x + y }
           .map { case (c1, c2) => c1 & c2 }

  /**
   * Form the product of multiple lattices, concatenating the abstraction
   * candidates.
   */
  def concat(lattices : Seq[ALattice]) : ALattice =
    ProductL(lattices).map {
      candidates => candidates.reduceLeft(_ ++ _)
    }

  /**
   * Lattices of arity 1 combining predicate, term, and inequality abstractions.
   */
  def buildPredTermIneqLattice(name  : String,
                               preds : Seq[(IFormula, Int)],
                               terms : Seq[(ITerm, Int)],
                               ineqs : Seq[(ITerm, Int)]) : ALattice = {
    import IExpression._
    val elements : Seq[Seq[(IExpression, Int)]] = Seq(preds, terms, ineqs)

    PowerSetLattice.invertedProductWithCosts(elements).map {
      case Seq(_selPreds, _selTerms, _selIneqs) =>
        new AbsCandidate {
          def arity = 1

          val selPreds = _selPreds.map(_.asInstanceOf[IFormula])
          val selTerms = _selTerms.map(_.asInstanceOf[ITerm])
          val selIneqs = _selIneqs.map(_.asInstanceOf[ITerm])

          def instantiate(_xa : Seq[List[ITerm]],
                          _xb : Seq[List[ITerm]]) : Seq[IFormula] = {
            val xa = _xa.head
            val xb = _xb.head
            val predRelation =
              and(selPreds map { p => subst(p, xa, 0) ==> subst(p, xb, 0) })
            val termRelation =
              and(selTerms map { t => subst(t, xa, 0) === subst(t, xb, 0) })
            val ineqRelation =
              and(selIneqs map { t => subst(t, xa, 0) <= subst(t, xb, 0) })
            Seq(predRelation &&& termRelation &&& ineqRelation)
          }

          override def toString = {
            val objs =
              (selPreds ++ selTerms).map(_.toString) ++
              selIneqs.map(l => s"<= $l")
            val objStr =
              objs.mkString(", ")
            if (name == "") s"<$objStr>" else s"<$name: $objStr>"
          }
        }
    }
  }

}