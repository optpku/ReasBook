/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_CentralLower

namespace FlatnessBits.Central
open scoped Matrix
variable {ι : Type} [Fintype ι]

def block (k : ℕ) := 512 * (k + 1)
def rounds (k q b : ℕ) := block k * ((q + k + b) * k + 1)

theorem half (k : ℕ) :
    (1 - (rate k : ℝ) / 8) ^ block k ≤ 1 / 2 := by
  let a := (rate k : ℝ) / 8
  obtain ⟨hs,ht,_⟩ := rate_bounds k
  have ha : 0 < a := by unfold a; positivity
  have hu : 0 ≤ 1 - a := by unfold a; linarith
  have he : (block k : ℝ) * a = 1 := by
    simp [block,a,rate]
    field_simp
    ring
  have hlo : 2 ≤ (1 + a) ^ block k := by
    have h := one_add_mul_le_pow (by linarith : -2 ≤ a) (block k)
    rw [he] at h
    linarith
  have hhi : (1 - a) ^ block k * (1 + a) ^ block k ≤ 1 := by
    rw [← mul_pow]
    exact pow_le_one₀ (mul_nonneg hu (by positivity)) (by nlinarith)
  change (1 - a) ^ block k ≤ 1 / 2
  linarith only [hhi,mul_le_mul_of_nonneg_left hlo (pow_nonneg hu (block k))]

theorem exhausted (k q b : ℕ) :
    ((2 : ℝ) ^ q) ^ k * (1 - (rate k : ℝ) / 8) ^ rounds k q b *
      ((k : ℝ) * 2 ^ b) ^ k < 1 := by
  have hk : (k : ℝ) ≤ 2 ^ k := by exact_mod_cast (show k < 2 ^ k from Nat.lt_two_pow_self).le
  have hf : 0 ≤ 1 - (rate k : ℝ) / 8 := by linarith [(rate_bounds k).2.1]
  unfold rounds
  rw [pow_mul (1 - _)]
  calc
    _ ≤ ((2 : ℝ) ^ q) ^ k * (1 / 2) ^ ((q + k + b) * k + 1) *
        ((2 : ℝ) ^ k * 2 ^ b) ^ k := by gcongr; exact half k
    _ = 1 / 2 := by
      rw [pow_succ,one_div,inv_pow,← pow_mul,← pow_add,← pow_mul,
        add_assoc q k b,add_mul,pow_add]
      field_simp
    _ < 1 := by norm_num

end FlatnessBits.Central
