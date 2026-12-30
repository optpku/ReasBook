/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_RoundedRadius

namespace FlatnessBits.Rounded
open scoped Matrix
open Central
variable {ι : Type} [Fintype ι]

theorem margin (k : ℕ) {u t R : ℝ} (hR : 0 ≤ R)
    (h : (1 + (rate k : ℝ) ^ 2) * u ≤ R) (he : |t| ≤ tol k * R) :
    u - t ≤ (1 - (rate k : ℝ) ^ 2 / 4) * R := by
  let s := (rate k : ℝ)
  obtain ⟨hs,ht,_⟩ := rate_bounds k
  have h₁ : s ^ 2 ≤ 1 := by unfold s; nlinarith
  have h₂ : 1 ≤ (1 + s ^ 2) * (1 - s ^ 2 / 2) := by
    nlinarith only [mul_le_mul_of_nonneg_right h₁ (sq_nonneg s)]
  have h₃ : u ≤ (1 - s ^ 2 / 2) * R := by
    apply le_of_mul_le_mul_left _ (by positivity : 0 < 1 + s ^ 2)
    rw [← mul_assoc]
    exact h.trans (le_mul_of_one_le_left hR h₂)
  have h₄ : tol k ≤ s ^ 2 / 4 := by unfold s; linarith [(costs k).2.2.1,sq_nonneg (rate k : ℝ)]
  change u - t ≤ (1 - s ^ 2 / 4) * R
  linarith only [h₃,(abs_le.mp (he.trans (mul_le_mul_of_nonneg_right h₄ hR))).1]

variable [DecidableEq ι]

theorem keeps (S U : State ι) (d : ι → ℚ) (hv : 0 < volume S) (hd : d ≠ 0)
    {w : ι → ℝ} {b : ℕ} (hb : Box (Central.advance S d) w (grid b))
    (he : Close (Central.advance S d) U (grid (places (Fintype.card ι) b)))
    (x : ι → ℝ) (hx : covers S x) (hc : col d ⬝ᵥ (x - col S.2) ≤ 0) :
    covers U x := by
  intro v
  obtain ⟨ha,hr⟩ := errors hb he v
  let T := Central.advance S d
  have h := direction S d hv hd
  obtain ⟨hs,ht,_⟩ := rate_bounds (Fintype.card ι)
  obtain ⟨hl,hh⟩ := tolerance _ h
  have hu : (1 + (rate (Fintype.card ι) : ℝ) ^ 2) * (v ⬝ᵥ (x - col T.2)) ≤
      rad (v ᵥ* realMat T.1) := by
    simp only [T,Central.advance,prod,shape,center _ _ _ h]
    exact preserve hx hc (pos h) (z := unit (d ᵥ* S.1)) (by rw [← row]; rfl)
      (normalized _ h) hs ht hl hh v
  have hf := (margin _ (nn _) hu ha).trans (radial _ _ hr)
  rw [← dotProduct_sub,sub_sub_sub_cancel_right] at hf
  exact hf

end FlatnessBits.Rounded
