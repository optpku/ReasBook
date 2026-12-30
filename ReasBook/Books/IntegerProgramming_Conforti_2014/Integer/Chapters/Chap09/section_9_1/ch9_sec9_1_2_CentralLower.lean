/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_CentralThickness

namespace FlatnessBits.Central
open scoped Matrix
variable {ι : Type} [Fintype ι]

variable [DecidableEq ι]

theorem inverse_bound {S : State ι} {w : ι → ℝ} {ρ : ℝ} (hp : 0 < ρ)
    (hb : Box S w ρ) (hv : 0 < volume S) (i j : ι) :
    |(realMat S.1)⁻¹ i j| ≤ ρ⁻¹ := by
  let e : ι → ℝ := Pi.single i (1 : ℝ)
  have hu := isUnit_iff_ne_zero.mpr (abs_pos.mp hv)
  have h := thickness hp hb (e ᵥ* (realMat S.1)⁻¹) j
  rw [Matrix.vecMul_vecMul,Matrix.nonsing_inv_mul _ hu,Matrix.vecMul_one] at h
  have he : rad e = 1 := by simp [rad,e]
  rw [he] at h
  rw [← one_div ρ,le_div_iff₀ hp]
  simpa [e,Matrix.single_vecMul] using h

theorem lower {S : State ι} {w : ι → ℝ} {ρ : ℝ} (hp : 0 < ρ)
    (hb : Box S w ρ) (hv : 0 < volume S) :
    1 ≤ volume S * ((Fintype.card ι : ℝ) * ρ⁻¹) ^ Fintype.card ι := by
  have h := Matrix.det_le (abv := AbsoluteValue.abs) (inverse_bound hp hb hv)
  rw [nsmul_eq_mul] at h
  have h1 : volume S * |(realMat S.1)⁻¹.det| = 1 := by
    have hu := isUnit_iff_ne_zero.mpr (abs_pos.mp hv)
    rw [volume,← abs_mul,← Matrix.det_mul,Matrix.mul_nonsing_inv _ hu,Matrix.det_one,abs_one]
  rw [← h1,mul_pow]
  apply mul_le_mul_of_nonneg_left _ hv.le
  exact h.trans (mul_le_mul_of_nonneg_right
    (by exact_mod_cast Nat.factorial_le_pow (Fintype.card ι)) (by positivity))

end FlatnessBits.Central
