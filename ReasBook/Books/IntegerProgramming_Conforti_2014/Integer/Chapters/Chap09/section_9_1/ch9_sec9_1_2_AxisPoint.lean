/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_AxisPair

/-! The coordinate operations of SharpPoint, with both contractions
driven by the dimension on the tape. -/
namespace FlatnessBits.AxisPoint
open Binary BitRoutine FieldOps FieldOffset Columns AxisPair AxisFold
open scoped Matrix
attribute [local irreducible] AxisPair.firstTable AxisPair.secondTable AxisPair.center
  AxisFold.dot AxisVisit.each LineNearest.nearest GaugeCheck.cast
variable {n : ℕ} (U V : ZMatrix n) (M : Shape n) (a : Fin n → ℚ)

def localPoint := (dot rowDim (GaugeCheck.cast firstTable) (withoutRow center)).seq
  LineNearest.nearest
def point := (dot rowDim (GaugeCheck.cast secondTable)
  (GaugeCheck.cast (withoutRow localPoint))).seq RowArithmetic.num
def vectorCode := AxisVisit.each dim point

theorem rounded (i : Fin n) :
    localPoint.Emits (natural i.val ++ input U V M a)
      (integer (round ((U.map (Int.castRingHom ℚ) *ᵥ a) i))) :=
  chain (evaluated (count U V M a i) (U.map (Int.castRingHom ℚ) i) a
    (fun j => GaugeCheck.as_rat (first_ok U V M a i j))
    (fun j => ignore_row _ _ (center_ok U V M a j))) (LineNearest.evaluated _)

theorem cast_dot (x y : Fin n → ℤ) :
    (fun j => (x j : ℚ)) ⬝ᵥ (fun j => (y j : ℚ)) = ((x ⬝ᵥ y : ℤ) : ℚ) := by
  simp [dotProduct]

theorem coordinate (i : Fin n) :
    point.Emits (natural i.val ++ input U V M a) (integer (RoundPoint.point a U V i)) := by
  let u := fun j => round ((U.map (Int.castRingHom ℚ) *ᵥ a) j)
  have h := evaluated (count U V M a i) (fun j => (V i j : ℚ)) (fun j => (u j : ℚ))
    (fun j => GaugeCheck.as_rat (second_ok U V M a i j))
    (fun j => GaugeCheck.as_rat (ignore_row i.val j.val (rounded U V M a j)))
  rw [cast_dot (V i) u] at h
  exact SharpInverse.integral h

theorem vector_ok :
    vectorCode.Emits (input U V M a) (vector (RoundPoint.point a U V)) := by
  rw [vector,List.ofFn_eq_map,List.flatMap_map]
  exact AxisVisit.each_spec (dim_ok U V M a) _ (coordinate U V M a)

end FlatnessBits.AxisPoint
