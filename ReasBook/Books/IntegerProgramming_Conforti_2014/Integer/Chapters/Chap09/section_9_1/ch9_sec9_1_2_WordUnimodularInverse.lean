/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_WordCenters

/-! Reuse the rational column solves on the integer input. For a
unimodular matrix each output denominator is one. Taking numerators
is host decoding and is excluded from the arithmetic count. -/
namespace FlatnessBits.WordUnimodularInverse
open Columns Polynomial
variable {n : ℕ} (V : ZMatrix n)

def cast : Shape n := V.map (Int.castRingHom ℚ)

def run : Option (ZMatrix n × ℕ) := do
  let (D,t) ← WordShapeInverse.run (cast V)
  return (D.map Rat.num,t)

theorem size : rational_matrix_encoding_size (cast V) ≤ 2 * RestoreSize.matrixSize V := by
  unfold rational_matrix_encoding_size RestoreSize.matrixSize
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ ↦ WordPoint.cast_size (V i)

theorem regular (hv : IsUnit V.det) : IsUnit (cast V).det := by
  rw [show (cast V).det = (Int.castRingHom ℚ) V.det from ((Int.castRingHom ℚ).map_det V).symm]
  exact hv.map _

theorem execution (hv : IsUnit V.det) :
    run V = some (V⁻¹,WordShapeInverse.cost (cast V)) := by
  have hi : (cast V)⁻¹ = cast (V⁻¹) := by
    apply Matrix.inv_eq_right_inv
    let f : ZMatrix n →+* Shape n := (Int.castRingHom ℚ).mapMatrix
    change f V * f (V⁻¹) = 1
    rw [← map_mul, Matrix.mul_nonsing_inv V hv, map_one]
  have hd : (cast (V⁻¹)).map Rat.num = V⁻¹ := by
    ext
    simp [cast]
  simp [run,WordShapeInverse.execution _ (regular V hv),Checked.inverse_q _ (regular V hv),hi,hd]

theorem certified (k : ℕ) : ∃ p : Polynomial ℕ, ∀ M : ZMatrix k, IsUnit M.det →
    ∃ t, run M = some (M⁻¹,t) ∧ t ≤ p.eval (RestoreSize.matrixSize M) := by
  obtain ⟨p,hp⟩ := WordShapeInverse.polynomial k
  refine ⟨p.comp (2*X),?_⟩
  intro M hm
  refine ⟨_,execution M hm,?_⟩
  rw [eval_comp,eval_mul,eval_ofNat,eval_X]
  exact (Nat.le_add_right _ _).trans ((hp _ (regular M hm)).trans (evalMono _ (size M)))

end FlatnessBits.WordUnimodularInverse
