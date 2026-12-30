/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_RoundedGap

namespace FlatnessBits.Rounded
open scoped Matrix
open Central
variable {ι : Type} [Fintype ι]

def places (k b : ℕ) := b + 15 + 3 * k + (k * k + k + k)
noncomputable def grid (p : ℕ) := ((2 : ℝ) ^ p)⁻¹
noncomputable def guardSize (k : ℕ) := (2 : ℝ) ^ (k * k + k + k)
noncomputable def tol (k : ℕ) := (rate k : ℝ) ^ 2 / 8 / guardSize k

theorem grid_pos (p : ℕ) : 0 < grid p := by unfold grid; positivity

theorem guard_bounds (k : ℕ) : 1 ≤ guardSize k ∧ (k : ℝ) ≤ guardSize k ∧
    (k.factorial : ℝ) * ((k : ℝ) * 2 ^ k) ≤ guardSize k := by
  have hk : (k : ℝ) ≤ 2 ^ k := by exact_mod_cast (show k ≤ 2 ^ k from Nat.lt_two_pow_self.le)
  have hf : (k.factorial : ℝ) ≤ (2 ^ k : ℝ) ^ k := by
    exact_mod_cast (Nat.factorial_le_pow k).trans (Nat.pow_le_pow_left Nat.lt_two_pow_self.le k)
  unfold guardSize
  refine ⟨one_le_pow₀ (by norm_num),hk.trans (pow_le_pow_right₀ (by norm_num) (by omega)),?_⟩
  rw [pow_add,pow_add,pow_mul,mul_assoc]
  gcongr

theorem costs (k : ℕ) :
    0 < tol k ∧ tol k ≤ 1 ∧ tol k ≤ (rate k : ℝ) ^ 2 / 8 ∧
    (k : ℝ) * tol k ≤ (rate k : ℝ) ^ 2 / 8 ∧
    (k.factorial : ℝ) * ((k : ℝ) * 2 ^ k * tol k) ≤ (rate k : ℝ) ^ 2 / 8 := by
  obtain ⟨ha,hb,hc⟩ := guard_bounds k
  obtain ⟨hs,ht,_⟩ := rate_bounds k
  have hp : 0 < guardSize k := by linarith
  have he : 0 < tol k := by unfold tol; positivity
  have hm : guardSize k * tol k = (rate k : ℝ) ^ 2 / 8 := by
    unfold tol
    rw [mul_div_cancel₀ _ hp.ne']
  have hu : tol k ≤ (rate k : ℝ) ^ 2 / 8 :=
    (le_mul_of_one_le_left he.le ha).trans hm.le
  rw [← mul_assoc (k.factorial : ℝ)]
  exact ⟨he,by nlinarith,hu,(mul_le_mul_of_nonneg_right hb he.le).trans hm.le,
    (mul_le_mul_of_nonneg_right hc he.le).trans hm.le⟩

theorem allowance (k b : ℕ) :
    (k : ℝ) * grid (places k b) ≤ tol k * grid b := by
  have hk : (k : ℝ) + 1 ≤ 2 ^ k := by exact_mod_cast (show k + 1 ≤ 2 ^ k from Nat.lt_two_pow_self)
  have hc : (k : ℝ) * (k + 1 : ℝ) ^ 2 ≤ (2 ^ k : ℝ) ^ 3 := by
    have hk0 : (k : ℝ) ≤ 2 ^ k := by linarith
    rw [pow_succ' (2 ^ k : ℝ) 2]
    gcongr
  have he : (rate k : ℝ) = 1 / (64 * (k + 1 : ℝ)) := by simp [rate]
  unfold grid places tol guardSize
  rw [he,pow_add,pow_add,pow_add (2 : ℝ) b 15,mul_comm 3 k,pow_mul]
  field_simp
  nlinarith only [hc]

end FlatnessBits.Rounded
