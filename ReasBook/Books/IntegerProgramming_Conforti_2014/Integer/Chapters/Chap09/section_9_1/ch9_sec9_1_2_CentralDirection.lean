/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_CentralStep

namespace FlatnessBits.Central
open scoped Matrix
variable {ι : Type} [Fintype ι]

noncomputable def unit (u : ι → ℚ) := (rad (col u))⁻¹ • col u
noncomputable def offset (u : ι → ℚ) : ℝ :=
  (rate (Fintype.card ι) : ℝ) / (ceilingRoot (u ⬝ᵥ u) : ℝ) * rad (col u)

theorem normalized (u : ι → ℚ) (h : col u ≠ 0) : unit u ⬝ᵥ unit u = 1 := by
  have hr := pos h
  rw [unit,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,← square]
  field_simp

theorem tolerance (u : ι → ℚ) (h : col u ≠ 0) :
    let s := (rate (Fintype.card ι) : ℝ)
    s / 2 ≤ offset u ∧ offset u ≤ s := by
  intro s
  have hs : 0 < s := (rate_bounds _).1
  have hr := pos h
  have hq : 0 < (u ⬝ᵥ u) := by
    apply Rat.cast_pos (K := ℝ) |>.mp
    rw [norm_sq]
    positivity
  obtain ⟨hl,hu⟩ := approx _ hq
  rw [norm_sq,Real.sqrt_sq (nn _)] at hl hu
  have hp := hr.trans_le hl
  change s / 2 ≤ s / _ * _ ∧ s / _ * _ ≤ s
  rw [div_mul_eq_mul_div,le_div_iff₀ hp,div_le_iff₀ hp]
  constructor <;> nlinarith

theorem center (B : Sq ι) (c u : ι → ℚ) (h : col u ≠ 0) :
    col (move B c u) = col c - offset u • (realMat B *ᵥ unit u) := by
  have hr := pos h
  rw [unit,Matrix.mulVec_smul,smul_smul,offset,mul_assoc,mul_inv_cancel₀ hr.ne',mul_one]
  ext i
  simp [move,col,realMat,Matrix.mulVec,dotProduct]

variable [DecidableEq ι]
theorem shape (u : ι → ℚ) :
    realMat (update u) = cut (rate (Fintype.card ι)) (unit u) := by
  ext i j
  change ((update u i j : ℚ) : ℝ) = _
  have he : (((1 : Sq ι) i j : ℚ) : ℝ) = (1 : Matrix ι ι ℝ) i j := by
    by_cases hij : i = j <;> simp [Matrix.one_apply,hij]
  simp only [update,cut,Matrix.smul_apply,smul_eq_mul,Matrix.add_apply,Matrix.vecMulVec_apply,
    Rat.cast_mul,Rat.cast_add,Rat.cast_pow,Rat.cast_div,Rat.cast_ofNat,Rat.cast_neg,
    Rat.cast_one,norm_sq,he,unit,Pi.smul_apply,col]
  ring

end FlatnessBits.Central
