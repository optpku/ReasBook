/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.Order.ToIntervalMod
public import Mathlib.Data.Real.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# Division with remainder in a prescribed interval
-/

public section

namespace Int

/--
Theorem 1.1.6. Let `a, b : ℤ` with `b > 0`, and let `x : ℝ`. Then there exist unique `q, r : ℤ`
such that `a = b * q + r` and `r ∈ [x, x + b)`.

This generalizes the division-with-remainder property (item 1.1.5, the case `x = 0`) by placing the
remainder in an arbitrary half-open interval of length `b`. Uniqueness is simultaneous for the
pair: any other pair `q', r'` satisfying the same equation and interval membership has `q' = q`
and `r' = r`.

Mathlib owns the interval-reduction mathematics as `toIcoDiv` and `toIcoMod`, over an Archimedean
linearly ordered additive commutative group. Those operations act at the interval base, so an
arbitrary real base `x` is handled by the real-valued quotient `⌊((a : ℝ) - x) / b⌋`; the `toIcoDiv`
and `toIcoMod` owners are recorded in the labeled `#check` block below rather than duplicated.
The canonical real-base floor quotient is recorded in the `toIcoDiv_eq_floor_real_base` companion.
-/
theorem existsUnique_div_add_mem_Ico (a b : ℤ) (hb : 0 < b) (x : ℝ) :
    ∃ q r : ℤ,
      a = b * q + r ∧ (((r : ℤ) : ℝ) ∈ Set.Ico x (x + (b : ℝ)) ∧
        ∀ q' r' : ℤ,
          a = b * q' + r' → (((r' : ℤ) : ℝ) ∈ Set.Ico x (x + (b : ℝ))) →
            q' = q ∧ r' = r) := by
  have hbR : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  let q := toIcoDiv hbR x (a : ℝ)
  let r := a - b * q
  have hr : ((r : ℤ) : ℝ) ∈ Set.Ico x (x + (b : ℝ)) := by
    have h := (toIcoDiv_eq_iff hbR).mp (rfl : toIcoDiv hbR x (a : ℝ) = q)
    simpa only [r, Int.cast_sub, Int.cast_mul, zsmul_eq_mul, mul_comm] using h
  refine ⟨q, r, by dsimp [r]; omega, hr, ?_⟩
  intro q' r' heq hr'
  have hreal : (a : ℝ) = (b : ℝ) * (q' : ℝ) + (r' : ℝ) := by exact_mod_cast heq
  have hrew : (a : ℝ) - q' • (b : ℝ) = (r' : ℝ) := by
    rw [zsmul_eq_mul, mul_comm (q' : ℝ), hreal, add_sub_cancel_left]
  have hq' : q' = q := ((toIcoDiv_eq_iff hbR).mpr (hrew ▸ hr')).symm
  refine ⟨hq', ?_⟩
  rw [hq'] at heq
  dsimp [r]
  omega

/--
For integers `a` and `b` with `b > 0` and a real base `x`, some integer remainder `r` lies in
`[x, x + b)` and satisfies `a = b * q + r` for some integer quotient `q`.
-/
theorem exists_div_add_mem_Ico (a b : ℤ) (hb : 0 < b) (x : ℝ) :
    ∃ q r : ℤ, a = b * q + r ∧ ((r : ℤ) : ℝ) ∈ Set.Ico x (x + (b : ℝ)) := by
  obtain ⟨q, r, heq, hr, _⟩ := existsUnique_div_add_mem_Ico a b hb x
  exact ⟨q, r, heq, hr⟩

/--
For integers `a` and `b` with `0 < b`, the real-base floor quotient of `(a : ℝ)` in `[x, x + b)`
is `⌊((a : ℝ) - x) / b⌋`.
-/
theorem toIcoDiv_eq_floor_real_base (a b : ℤ) (hbR : (0 : ℝ) < (b : ℝ)) (x : ℝ) :
    (toIcoDiv hbR x (a : ℝ) : ℤ) = ⌊((a : ℝ) - x) / (b : ℝ)⌋ := by
  exact toIcoDiv_eq_floor hbR x (a : ℝ)

/--
For integers `a` and `b` with `0 < b` and a real base `x`, the real remainder
`toIcoMod hbR x (a : ℝ)` lies in `[x, x + b)` and reassembles with the real quotient
`toIcoDiv hbR x (a : ℝ)` as `(a : ℝ) = toIcoMod hbR x (a : ℝ) + toIcoDiv hbR x (a : ℝ) * b`.
-/
theorem toIcoMod_real_base_spec (a b : ℤ) (hbR : (0 : ℝ) < (b : ℝ)) (x : ℝ) :
    (toIcoMod hbR x (a : ℝ) : ℝ) ∈ Set.Ico x (x + (b : ℝ)) ∧
      (a : ℝ) = (toIcoMod hbR x (a : ℝ) : ℝ) + (toIcoDiv hbR x (a : ℝ) : ℝ) * (b : ℝ) := by
  exact ⟨toIcoMod_mem_Ico hbR x (a : ℝ), by
    simpa only [zsmul_eq_mul] using (toIcoMod_add_toIcoDiv_zsmul hbR x (a : ℝ)).symm⟩

/-
Labeled `#check` block: the canonical owners and the API underlying the interval-reduction
presentation of Theorem 1.1.6.
-/
#check @toIcoMod_eq_iff
#check @toIcoDiv_eq_iff
#check @toIcoMod_mem_Ico
#check @toIcoMod_add_toIcoDiv_zsmul
#check @toIcoDiv_eq_floor

end Int

end
