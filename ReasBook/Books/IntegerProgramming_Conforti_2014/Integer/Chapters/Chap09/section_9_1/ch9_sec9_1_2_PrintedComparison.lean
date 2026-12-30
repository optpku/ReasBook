/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_PrintedCoefficient
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_RationalAdjacent

namespace FlatnessBits.PrintedComparison
open Binary BitRoutine Conforti96 RationalOrthogonal RationalAdjacent
open OrthogonalRatioCode PrintedCoefficient VertexQuotient
attribute [local irreducible] GaugeProduct.product GaugeProduct.difference
  TrialTransport.plus SimplexRows.dot rows PrintedCoefficient.read
variable {n : ℕ} {s : Bits}

def weighted (q : ℚ) (f : Codes n) :=
  GaugeProduct.product (literal q) (SimplexRows.dot f f)

theorem weight (q : ℚ) {f : Codes n} {x : Vec n} (h : Emits f s x) :
    (weighted q f).Emits s (rational (q * (x ⬝ᵥ x))) :=
  GaugeProduct.times (constantQ q s) (SimplexRows.evaluated _ _ x x h h)

variable (D : VertexDeterminant.Table n) (u : CutMatrix.Code n)

def testVector (j k : Fin n) : Codes n :=
  fun i => TrialTransport.plus (rows D u j i)
    (GaugeProduct.product (PrintedCoefficient.read D u j k) (rows D u k i))

def test (i : Fin (n - 1)) :=
  (GaugeProduct.difference (weighted 4 (testVector D u (right n i) (left n i)))
    (weighted 3 (rows D u (left n i)))).seq VertexConstraint.sign

variable (B : RationalBasis n) (U : Change n)
  (hd : VertexDeterminant.Reads D s B.basisMatrix) (hu : CutMatrix.Produces u s U)
include hd hu

theorem formed (j k : Fin n) : Emits (testVector D u j k) s (probe B U j k) := by
  have hr := rows_ok D u B U hd hu
  exact fun i => TrialTransport.added (hr j i)
    (GaugeProduct.times (emitted D u B U hd hu j k) (hr k i))

theorem computed (i : Fin (n - 1)) : (test D u i).Emits s [bad B U i] := by
  have hx := weight 4 (formed D u B U hd hu (right n i) (left n i))
  have hy := weight 3 (rows_ok D u B U hd hu (left n i))
  simpa only [test, bad, sub_neg] using
    chain (GaugeProduct.minus hx hy) (VertexConstraint.negative _)

end FlatnessBits.PrintedComparison
