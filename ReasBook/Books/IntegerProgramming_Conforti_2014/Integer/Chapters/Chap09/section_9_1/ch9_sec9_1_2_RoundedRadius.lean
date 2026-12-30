/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_RoundedDecay

namespace FlatnessBits.Rounded
open scoped Matrix
open Central
variable {ι : Type} [Fintype ι]

theorem radial (a c : ι → ℝ)
    (h : ∀ i, |c i - a i| ≤ tol (Fintype.card ι) * rad a) :
    (1 - (rate (Fintype.card ι) : ℝ)^2 / 4) * rad a ≤ rad c := by
  let k := Fintype.card ι
  let R := rad a
  let s := (rate k : ℝ)
  obtain ⟨hs,ht,_⟩ := rate_bounds k
  obtain ⟨hp,_,_,hb,_⟩ := costs k
  have hR : 0 ≤ R := nn _
  have he : R^2 - rad c ^ 2 ≤ s^2 / 4 * R^2 := by
    calc
      _ = ∑ i, (a i * a i - c i * c i) := by
        rw [Finset.sum_sub_distrib,show R = rad a from rfl,square,square]
        rfl
      _ ≤ ∑ _i : ι, (2 * tol k * R^2) := by
        apply Finset.sum_le_sum
        intro i _
        have hi := h i
        rw [abs_sub_comm] at hi
        have ha := mul_le_mul (coordinate a i) hi (abs_nonneg _) hR
        rw [← abs_mul] at ha
        nlinarith only [(abs_le.mp ha).2,sq_nonneg (a i - c i)]
      _ = 2 * (k * tol k) * R^2 := by
        rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
        unfold k
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by unfold s; linarith) (sq_nonneg R)
  have hf : (1 - s^2 / 4)^2 ≤ 1 - s^2 / 4 :=
    by
      rw [sq]
      exact mul_le_of_le_one_right (by unfold s; nlinarith) (by nlinarith)
  apply le_of_sq_le_sq _ (nn c)
  rw [mul_pow]
  exact (mul_le_mul_of_nonneg_right hf (sq_nonneg R)).trans (by linarith only [he])

end FlatnessBits.Rounded
