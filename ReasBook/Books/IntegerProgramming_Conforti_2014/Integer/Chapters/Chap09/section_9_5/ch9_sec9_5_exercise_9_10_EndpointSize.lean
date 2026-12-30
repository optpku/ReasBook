/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_5.ch9_sec9_5_exercise_9_10_Endpoints

/-! Sizes of the computed projection endpoints. This controls the encoded
outputs, independently of compactness or the work needed to form the rows. -/
namespace FlatnessBits.Endpoints

open EncodingSize

private theorem mul_bits (x y : ℕ) : (x * y).size ≤ x.size + y.size := by
  rw [Nat.size_le, pow_add]
  exact Nat.mul_lt_mul_of_lt_of_lt (Nat.lt_size_self _) (Nat.lt_size_self _)

private theorem divInt_size (u v : ℤ) (hv : v ≠ 0) :
    EncodingSize.rational (Rat.divInt u v) ≤ u.natAbs.size + v.natAbs.size + 1 := by
  have hd : (Rat.divInt u v).den ≤ v.natAbs := by
    simpa using Int.natAbs_le_of_dvd_ne_zero (Rat.den_dvd u v) hv
  have hn : (Rat.divInt u v).num.natAbs ≤ u.natAbs := by
    by_cases hu : u = 0
    · rw [(Rat.divInt_eq_zero hv).mpr hu,hu]
      simp
    exact Int.natAbs_le_of_dvd_ne_zero (Rat.num_dvd u hv) hu
  rw [rational_eq]
  exact Nat.add_le_add (Nat.add_le_add (Nat.size_le_size hn) (Nat.size_le_size hd)) le_rfl

/-- Reduction of a fraction never increases either component. This estimate
also covers the totalized division-by-zero case in Lean. -/
theorem rational_div (x y : ℚ) :
    EncodingSize.rational (x / y) + 1 ≤ EncodingSize.rational x + EncodingSize.rational y := by
  by_cases hy : y = 0
  · subst y
    rw [div_zero, Nat.add_comm (EncodingSize.rational x)]
    exact Nat.add_le_add_left (by rw [rational_eq]; omega) _
  have hx : (x.den : ℤ) ≠ 0 := by exact_mod_cast x.den_ne_zero
  have he : x / y = Rat.divInt (x.num * y.den) (x.den * y.num) := by
    rw [← Rat.divInt_div_divInt, Rat.num_divInt_den, Rat.num_divInt_den]
  rw [he]
  have h := divInt_size (x.num * y.den) _ (mul_ne_zero hx (Rat.num_ne_zero.mpr hy))
  rw [Int.natAbs_mul,Int.natAbs_mul,Int.natAbs_natCast,Int.natAbs_natCast] at h
  rw [rational_eq x, rational_eq y]
  have hn := mul_bits x.num.natAbs y.den
  have hd := mul_bits x.den y.num.natAbs
  omega

variable {m K : ℕ} (A : Matrix (Fin m) (Fin 1) ℚ) (b : Fin m → ℚ)
    (ha : ∀ i, EncodingSize.rational (A i 0) ≤ K)
    (hb : ∀ i, EncodingSize.rational (b i) ≤ K)

include ha hb in
private theorem row_size (i : Fin m) :
    EncodingSize.rational (b i / A i 0) ≤ max 2 (2 * K - 1) := by
  have := (rational_div (b i) (A i 0)).trans (Nat.add_le_add (hb i) (ha i))
  omega

private theorem default_size (K : ℕ) : EncodingSize.rational 0 ≤ max 2 (2 * K - 1) := by
  have h : EncodingSize.rational 0 = 2 := by decide
  rw [h]
  exact le_max_left _ _

include ha hb in
theorem lo_size : EncodingSize.rational (Interval.lo A b) ≤ max 2 (2 * K - 1) := by
  unfold Interval.lo
  split
  · rename_i h
    obtain ⟨i,_,hi⟩ := Finset.mem_image.mp (Finset.max'_mem _ h)
    rw [← hi]
    exact row_size A b ha hb i
  · exact default_size K

include ha hb in
theorem hi_size : EncodingSize.rational (Interval.hi A b) ≤ max 2 (2 * K - 1) := by
  unfold Interval.hi
  split
  · rename_i h
    obtain ⟨i,_,hi⟩ := Finset.mem_image.mp (Finset.min'_mem _ h)
    rw [← hi]
    exact row_size A b ha hb i
  · exact default_size K

include ha hb in
theorem bounds_size {l u : ℚ} (he : bounds A b = some (l,u)) :
    EncodingSize.rational l ≤ max 2 (2 * K - 1) ∧
    EncodingSize.rational u ≤ max 2 (2 * K - 1) := by
  unfold bounds at he
  dsimp only at he
  split at he
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj he)
    exact ⟨lo_size A b ha hb,hi_size A b ha hb⟩
  · contradiction

end FlatnessBits.Endpoints
