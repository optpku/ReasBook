/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import Mathlib.Algebra.Order.AbsoluteValue.Basic
public import Mathlib.Algebra.Order.Ring.IsNonarchimedean
public import Mathlib.Analysis.SpecificLimits.Normed

@[expose] public section

open Filter
open scoped BigOperators Topology

universe u

namespace AbsoluteValue

variable {K : Type u} [Field K]

theorem ultrametric_iff_intCast_le_one {v : AbsoluteValue K ℝ} (_hv : v.IsNontrivial) :
    IsNonarchimedean (⇑v) ↔ ∀ n : ℤ, v (n : K) ≤ 1 := by
  refine ⟨fun h _ ↦ h.apply_intCast_le_one, ?_⟩
  intro h x y
  by_cases hx : x = 0
  · simp [hx, v.nonneg y]
  let M := max (v x) (v y)
  have hM : 0 < M := (v.pos hx).trans_le (le_max_left _ _)
  change v (x + y) ≤ M
  by_contra! hxy
  have hbound (n : ℕ) : v (x + y) ^ n ≤ ((n : ℝ) + 1) * M ^ n := by
    rw [← map_pow, add_pow]
    calc
      _ ≤ ∑ i ∈ Finset.range (n + 1), v (x ^ i * y ^ (n - i) * (n.choose i : K)) :=
        v.sum_le _ _
      _ ≤ ∑ _i ∈ Finset.range (n + 1), M ^ n := by
        apply Finset.sum_le_sum
        intro i hi
        have hi' : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        simp only [map_mul, map_pow]
        have hchoose : v (n.choose i : K) ≤ 1 := by
          simpa only [Int.cast_natCast] using h (n.choose i : ℤ)
        calc
          _ ≤ v x ^ i * v y ^ (n - i) :=
            mul_le_of_le_one_right (mul_nonneg (pow_nonneg (v.nonneg _) _)
              (pow_nonneg (v.nonneg _) _)) hchoose
          _ ≤ M ^ i * M ^ (n - i) :=
            mul_le_mul (pow_le_pow_left₀ (v.nonneg _) (le_max_left _ _) _)
              (pow_le_pow_left₀ (v.nonneg _) (le_max_right _ _) _)
              (pow_nonneg (v.nonneg _) _) (pow_nonneg hM.le _)
          _ = M ^ n := by rw [← pow_add, Nat.add_sub_of_le hi']
      _ = _ := by simp
  let r := v (x + y) / M
  have hr : 1 < r := (lt_div_iff₀ hM).2 (by simpa using hxy)
  have hratio (n : ℕ) : 1 ≤ ((n : ℝ) + 1) / r ^ n := by
    rw [le_div_iff₀ (pow_pos (zero_lt_one.trans hr) _), one_mul, show r ^ n =
      (v (x + y)) ^ n / M ^ n from div_pow .., div_le_iff₀ (pow_pos hM _)]
    exact hbound n
  have hlim : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) / r ^ n) atTop (𝓝 0) := by
    simpa [add_div] using (tendsto_pow_const_div_const_pow_of_one_lt 1 hr).add
      (tendsto_pow_const_div_const_pow_of_one_lt 0 hr)
  exact (not_le_of_gt zero_lt_one) (le_of_tendsto_of_tendsto' tendsto_const_nhds hlim hratio)

theorem ultrametric_of_intCast_le_one {v : AbsoluteValue K ℝ} (hv : v.IsNontrivial)
    (h : ∀ n : ℤ, v (n : K) ≤ 1) {x y : K} : v (x + y) ≤ v x ⊔ v y :=
  (ultrametric_iff_intCast_le_one hv).2 h x y

theorem intCast_le_one_of_ultrametric {v : AbsoluteValue K ℝ} (hv : v.IsNontrivial)
    (h : IsNonarchimedean (⇑v)) (n : ℤ) : v (n : K) ≤ 1 :=
  (ultrametric_iff_intCast_le_one hv).1 h n

end AbsoluteValue
