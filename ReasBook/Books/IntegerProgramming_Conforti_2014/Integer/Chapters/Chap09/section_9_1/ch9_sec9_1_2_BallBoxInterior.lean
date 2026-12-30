/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_BallBoxCommon

/-! Every unsuccessful lower triangular query keeps the same box.
The width is in independent lower triangular and center coordinates. -/
namespace FlatnessBits.BallBox
open Columns FlatnessSupport BallGain Precision
open scoped Matrix
variable {m n : ℕ}
variable (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)

theorem interior_box (hi : (interior (rational_matrix_polyhedron A b)).Nonempty)
    (hc : IsCompact (rational_matrix_polyhedron A b)) :
    ∃ (B₀ : Matrix (Fin n) (Fin n) ℝ) (c₀ : Fin n → ℝ), Lower B₀ ∧
      ∀ (E : Matrix (Fin n) (Fin n) ℝ) (e : Fin n → ℝ), Lower E →
      (∀ j k, |E j k| ≤ width A b) → (∀ j, |e j| ≤ width A b) →
      Preserved A b (B₀ + E) (c₀ + e) := by
  obtain ⟨B,c,hl,h⟩ := common A b hi hc
  let t := share A b
  let r := mesh (cap A b) / 2
  have ht : 0 < t := (budget A b).1
  have hr : 0 < r := by unfold r mesh cap; positivity
  have hr' : r + r = mesh (cap A b) := by unfold r; ring
  let I := r • (1 : Matrix (Fin n) (Fin n) ℝ)
  have hI : Lower I := by
    intro i j hij
    simp [I,hij.ne]
  refine ⟨mix t B I,mix t c (mean A b),lower hl hI,?_⟩
  intro E e hE ha hb
  have small' (x : ℝ) (hx : |x| ≤ width A b) : |t⁻¹ * x| ≤ r := by
    rw [abs_mul,abs_of_pos (inv_pos.mpr ht)]
    exact (inv_mul_le_iff₀ ht).mpr hx
  let V := I + t⁻¹ • E
  let v := mean A b + t⁻¹ • e
  have hv : Lower V := by
    intro i j hij
    simp [V,hI i j hij,hE i j hij]
  have hp (i) : 0 ≤ V i i := by
    simp only [V,I,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply_eq,mul_one]
    linarith [(abs_le.mp (small' _ (ha i i))).1]
  have hm (i j) : |V i j| ≤ mesh (cap A b) := by
    simp only [V,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
    apply (abs_add_le _ _).trans
    apply le_trans _ hr'.le
    apply add_le_add _ (small' _ (ha i j))
    by_cases he : i = j
    · simp [I,he,abs_of_pos hr]
    · simp [I,he,hr.le]
  have hw (i) : |v i - mean A b i| ≤ mesh (cap A b) := by
    simp only [v,Pi.add_apply,Pi.smul_apply,smul_eq_mul,add_sub_cancel_left]
    exact (small' _ (hb i)).trans (by linarith)
  have hk := h V v hv hp hm hw
  change Preserved A b (mix t B V) (mix t c v) at hk
  simpa only [V,v,mix,smul_add,smul_inv_smul₀ ht.ne',add_assoc] using hk

end FlatnessBits.BallBox
