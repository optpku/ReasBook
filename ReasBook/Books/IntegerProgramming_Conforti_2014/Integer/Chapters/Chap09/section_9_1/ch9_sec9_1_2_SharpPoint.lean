/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_SharpChoice

namespace FlatnessBits.SharpPoint
open Binary BitRoutine Columns RowArithmetic
open scoped Matrix
attribute [local irreducible] CutDot.routine LineNearest.nearest mul CutMatrix.dot
variable {n : ℕ} {s : Bits} (u v : CutMatrix.Code n) (c : Fin n → BitRoutine)

def localPoint (i : Fin n) := (CutDot.routine c (u i)).seq LineNearest.nearest
def point (i : Fin n) := CutMatrix.dot (fun j => mul (v i j) (localPoint u c j))

variable (U V : ZMatrix n) (a : Fin n → ℚ)

theorem rounded (hu : CutMatrix.Produces u s U) (hc : ∀ k, (c k).Emits s (rational (a k)))
    (i : Fin n) : (localPoint u c i).Emits s
      (integer (round ((U.map (Int.castRingHom ℚ) *ᵥ a) i))) := by
  have e : (U.map (Int.castRingHom ℚ) *ᵥ a) i = ∑ k, a k * (U i k : ℚ) := by
    change (fun k => (U i k : ℚ)) ⬝ᵥ a = _
    rw [dotProduct_comm]
    rfl
  rw [e]
  exact chain (CutDot.computes _ _ a (U i) hc (hu i)) (LineNearest.evaluated _)

theorem evaluated (hu : CutMatrix.Produces u s U) (hv : CutMatrix.Produces v s V)
    (hc : ∀ k, (c k).Emits s (rational (a k))) (i : Fin n) :
    (point u v c i).Emits s (integer (RoundPoint.point a U V i)) :=
  CutMatrix.aggregate _ (fun j => V i j * round ((U.map (Int.castRingHom ℚ) *ᵥ a) j))
    (fun j => multiplied (hv i j) (rounded u c U a hu hc j))

end FlatnessBits.SharpPoint
