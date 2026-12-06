/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Data.Int.ModEq

/-!
# The integer representative of a congruence class in `[x, x + n)`

For `n a : ℤ` and a real origin `x`, the integer `Int.ModEq.residue n a x` is the unique
integer congruent to `a` modulo `n` in the half-open interval `[x, x + n)`. It is computed as
`⌈x⌉ + (a - ⌈x⌉) % n`, i.e. the ceiling of the origin plus the canonical nonnegative remainder
of `a - ⌈x⌉` modulo `n`.

This is reusable infrastructure for Theorem 2.2.3; consumers that only need the interval
representative should import this module rather than the full theorem file.
-/

public section

namespace Int.ModEq

/-- The unique integer congruent to `a` modulo `n` in the half-open interval `[x, x + n)`:
the ceiling `⌈x⌉` plus the integer remainder of `a - ⌈x⌉` modulo `n`. -/
@[expose] noncomputable def residue (n a : ℤ) (x : ℝ) : ℤ := ⌈x⌉ + (a - ⌈x⌉) % n

/-- The defining computation of the interval representative: `residue n a x` is the ceiling of the
origin plus the nonnegative integer remainder of `a - ⌈x⌉` modulo `n`. -/
theorem residue_eq_ceil_add_emod (n a : ℤ) (x : ℝ) :
    residue n a x = ⌈x⌉ + (a - ⌈x⌉) % n :=
  rfl

/-- For `0 < n`, the interval representative splits as the rounded-up integer origin plus the nonnegative
integer offset `(a - ⌈x⌉) % n`. -/
theorem residue_eq_origin_add_offset (n a : ℤ) (x : ℝ) (hn : 0 < n) :
    (residue n a x : ℝ) = (⌈x⌉ : ℤ) + (((a - ⌈x⌉) % n : ℤ) : ℝ) := by
  rw [residue_eq_ceil_add_emod, Int.cast_add]

/-- For `0 < n`, the interval representative `residue n a x` lies in `[x, x + n)`. -/
theorem residue_mem_interval (n a : ℤ) (x : ℝ) (hn : 0 < n) :
    (residue n a x : ℝ) ∈ Set.Ico x (x + n) := by
  rw [residue_eq_origin_add_offset n a x hn]
  have h0 : (0 : ℝ) ≤ (((a - ⌈x⌉) % n : ℤ) : ℝ) := by
    exact_mod_cast Int.emod_nonneg (a - ⌈x⌉) (ne_of_gt hn)
  have hh : ((((a - ⌈x⌉) % n : ℤ) : ℝ)) ≤ (n : ℝ) - 1 := by
    have h := Int.emod_lt_of_pos (a - ⌈x⌉) hn
    exact_mod_cast (show (a - ⌈x⌉) % n ≤ n - 1 by omega)
  exact ⟨by linarith [Int.le_ceil x], by linarith [Int.ceil_lt_add_one x]⟩

/-- For `0 < n`, the interval representative `residue n a x` is congruent to `a` modulo `n`. -/
theorem residue_modEq (n a : ℤ) (x : ℝ) (hn : 0 < n) :
    residue n a x ≡ a [ZMOD n] := by
  rw [residue_eq_ceil_add_emod]
  simpa using (Int.mod_modEq (a - ⌈x⌉) n).add_left ⌈x⌉

/-- Any integer in `[x, x + n)` congruent to `a` modulo `n` equals the interval
representative `residue n a x`, for `0 < n`. -/
theorem eq_residue_of_mem_interval_and_modEq (n a : ℤ) (x : ℝ) (hn : 0 < n) {z : ℤ}
    (hz : (z : ℝ) ∈ Set.Ico x (x + n)) (hz_mod : z ≡ a [ZMOD n]) :
    z = residue n a x := by
  have hlo : ⌈x⌉ ≤ z := Int.ceil_le.mpr hz.1
  have hhi : z < ⌈x⌉ + n := by
    exact_mod_cast (hz.2.trans_le (add_le_add_left (Int.le_ceil x) (n : ℝ)))
  have hmod := (hz_mod.sub_right ⌈x⌉).eq
  rw [Int.emod_eq_of_lt (by omega : 0 ≤ z - ⌈x⌉) (by omega : z - ⌈x⌉ < n)] at hmod
  rw [residue_eq_ceil_add_emod]
  omega

end Int.ModEq
