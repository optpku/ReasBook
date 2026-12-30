/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_RoundedGrowth

namespace FlatnessBits.Rounded
open scoped Matrix
open Central
variable {ι : Type} [Fintype ι]

/-- The integral part of a rounded entry and the binary precision may differ. -/
theorem down_length (p q : ℕ) (x : ℚ) (hx : |(down p x : ℝ)| ≤ 2 ^ q) :
    EncodingSize.rational (down p x) ≤ q + 2 * p + 3 := by
  have he : (⌊x * 2 ^ p⌋ : ℝ) = (down p x : ℝ) * 2 ^ p := by
    simp [down,Rat.divInt_eq_div]
  have hb : |(⌊x * 2 ^ p⌋ : ℝ)| < (2 : ℝ) ^ (q + p + 1) := by
    rw [he,abs_mul,abs_of_pos (by positivity : (0:ℝ) < 2 ^ p)]
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right hx (by positivity))
    rw [← pow_add]
    exact pow_lt_pow_right₀ (by norm_num) (by omega)
  have hn : ⌊x * 2 ^ p⌋.natAbs.size ≤ q + p + 1 := by
    apply Nat.size_le.mpr
    rw [← Int.cast_abs,← Int.natCast_natAbs,Int.cast_natCast] at hb
    exact_mod_cast hb
  have hd : ((2:ℤ) ^ p).natAbs.size ≤ p + 1 := by
    apply Nat.size_le.mpr
    rw [Int.natAbs_pow]
    change 2 ^ p < 2 ^ (p + 1)
    exact pow_lt_pow_right₀ (by decide) (by omega)
  unfold down
  apply (Precision.reduced _ _ (by positivity)).trans
  omega

def width (k b q : ℕ) := q + 2 * places k b + 3

variable [DecidableEq ι]

theorem init_bound (q : ℕ) : bounded (initial ι q) (2 ^ q) := by
  constructor
  · intro i j
    rw [(start (ι := ι) q).2,Matrix.smul_apply,smul_eq_mul,abs_mul,
      abs_of_pos (by positivity : (0 : ℝ) < 2 ^ q)]
    apply mul_le_of_le_one_right (by positivity)
    by_cases h : i = j <;> simp [Matrix.one_apply,h]
  · intro i
    change |((0 : ℚ) : ℝ)| ≤ _
    simp

theorem width_step (b q : ℕ) (S : State ι) (d : ι → ℚ) (h : bounded S (2 ^ q)) :
    let T := step b S d
    let w := width (Fintype.card ι) b (q + (Fintype.card ι + 4))
    (∀ i j, EncodingSize.rational (T.1 i j) ≤ w) ∧ (∀ i, EncodingSize.rational (T.2 i) ≤ w) := by
  have ht := step_bound b S d h
  exact ⟨fun i j => down_length _ _ _ (ht.1 i j),fun i => down_length _ _ _ (ht.2 i)⟩

end FlatnessBits.Rounded
