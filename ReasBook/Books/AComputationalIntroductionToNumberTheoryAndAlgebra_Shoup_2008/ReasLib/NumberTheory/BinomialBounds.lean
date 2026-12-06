/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/

module

public import Mathlib.Data.Nat.Choose.Central
public import Mathlib.Data.Nat.Choose.Bounds
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Data.Rat.Defs

/-!
# Elementary bounds on the central and odd-row binomial coefficients

For every positive integer `m` the central binomial coefficient `Nat.centralBinom m = (2 * m).choose m`
is at least `2 ^ (2 * m) / (2 * m)`, viewed as a rational inequality with honest division, and the
odd-row coefficient `(2 * m + 1).choose m` is strictly less than `2 ^ (2 * m)`.

The first bound follows from the fact that `(2 * m).choose m` is the largest coefficient in the
binomial expansion of `(1 + 1) ^ (2 * m)`. The second is sharpened from the crude estimate
`n.choose k < 2 ^ n` by observing that `(2 * m + 1).choose m` occurs twice in the expansion of
`(1 + 1) ^ (2 * m + 1)`. Both estimates are used in the elementary argument that the density of the
primes is bounded above and below by constants.
-/

@[expose] public section

namespace Nat

/-- The central binomial coefficient is at least `2 ^ (2 * m) / (2 * m)`, i.e.
`(2 ^ (2 * m) : ℚ) / (2 * m) ≤ (centralBinom m : ℚ)`, for every positive integer `m`. -/
theorem centralBinom_ge_two_pow_div (m : ℕ) (hm : 0 < m) :
    (2 : ℚ) ^ (2 * m) / (2 * m) ≤ (centralBinom m : ℚ) :=
  by
    rw [div_le_iff₀ (by positivity : (0 : ℚ) < 2 * m), pow_mul]
    have h := four_pow_le_two_mul_self_mul_centralBinom m hm
    rw [mul_comm (centralBinom m : ℚ)]
    norm_num
    exact_mod_cast h

/-- The odd-row binomial coefficient satisfies `(2 * m + 1).choose m < 2 ^ (2 * m)` for every
positive integer `m`; this is strictly sharper than the general bound `n.choose k < 2 ^ n`. -/
theorem choose_two_mul_add_one_lt_two_pow (m : ℕ) (hm : 0 < m) :
    (2 * m + 1).choose m < 2 ^ (2 * m) :=
  by
    let q := 2 * m + 1
    have hsym : q.choose (m + 1) = q.choose m := by
      have hmq : m ≤ q := by omega
      have hd : q - m = m + 1 := by omega
      simpa only [hd] using Nat.choose_symm hmq
    have hne : m ∉ ({m+1} : Finset ℕ) := by simp
    have hzero : 0 ∉ ({m, m+1} : Finset ℕ) := by simp [hm.ne, hm.ne']
    have hsub : ({0,m,m+1} : Finset ℕ) ⊆ Finset.range (q+1) := by
      intro j hj
      simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_range] at hj ⊢
      rcases hj with rfl | rfl | rfl <;> omega
    have h := Finset.sum_le_sum_of_subset hsub (f := fun j => q.choose j)
    rw [Finset.sum_insert hzero, Finset.sum_insert hne, Finset.sum_singleton, Nat.choose_zero_right,
      hsym, Nat.sum_range_choose] at h
    change 1 + (q.choose m + q.choose m) ≤ 2 ^ (2 * m + 1) at h
    rw [pow_succ] at h
    change q.choose m < 2 ^ (2 * m)
    omega

end Nat
