/-
Authors: Yankun Wang
-/

module

public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Mathlib.Topology.Instances.ENat

/-!
# Lemma 5.1.2 (book: Lemma 5.3): Legendre's formula

Source (Shoup, §5.1, Lemma 5.3): if `n` is a positive integer, then for every prime `p`,
`ν_p(n!) = ∑_{k ≥ 1} ⌊n / p^k⌋`.

Here `ν_p(n!)` is the `p`-adic valuation of `n.factorial`, mathlib's `padicValNat p n.factorial`,
and `⌊n / p^k⌋` is natural-number division `n / p ^ k` (which is floor division). The sum over
`k ≥ 1` is written `∑' k : ℕ, (n / p ^ (k + 1) : ℕ∞)`, so that `k = 0` corresponds to `p ^ 1`.

Mathlib's `padicValNat_factorial` expresses the same sum over the finite range
`Finset.Ico 1 b` for any `b` with `Nat.log p n < b`; the companion lemma below
`Nat.sum_Ico_div_pow_eq_tsum` transports between that finite sum and the infinite sum, the latter
being genuinely finite because all terms vanish once `p ^ k > n`.
-/

namespace Nat

open Finset

@[expose] public section

/-- Lemma 5.1.2 (book: Lemma 5.3, Legendre's formula): for a positive integer `n` and a prime `p`,
the `p`-adic valuation of `n!` is the sum `∑_{k ≥ 1} ⌊n / p^k⌋` of the floor quotients, written as
`∑' k : ℕ, (n / p ^ (k + 1) : ℕ∞)`. The sum is taken in `ℕ∞` (extended naturals, with its
canonical order topology), where every term vanishes once `p ^ (k + 1) > n`; the equality sits in
`ℕ∞` through the natural coercion `ℕ → ℕ∞`. -/
public theorem padicValNat_factorial_eq_tsum (n : ℕ) (hn : 0 < n) {p : ℕ} [Fact p.Prime] :
    (padicValNat p n.factorial : ℕ∞) = ∑' k : ℕ, (n / p ^ (k + 1) : ℕ∞) := by
      rw [padicValNat_factorial (Nat.lt_succ_self (Nat.log p n))]
      push_cast
      rw [tsum_eq_sum (s := Finset.range (Nat.log p n))]
      · rw [Finset.sum_Ico_eq_sum_range]
        simp [Nat.add_comm]
      · intro k hk
        have hkn : Nat.log p n ≤ k := by simpa only [Finset.mem_range, not_lt] using hk
        have hz : n < p ^ (k + 1) := by
          by_contra h
          have hlog := Nat.le_log_of_pow_le (Fact.out : p.Prime).one_lt (le_of_not_gt h)
          omega
        simp [Nat.div_eq_of_lt hz]

/-- For a prime `p`, the finite Legendre sum `∑_{i ∈ Ico 1 (Nat.log p n + 1)} ⌊n / p^i⌋` of
`padicValNat_factorial` agrees with the infinite sum `∑' k : ℕ, (n / p ^ (k + 1) : ℕ∞)`:
both enumerate `⌊n / p^i⌋` for `i ≥ 1`, and since `p ≥ 2`, every term with `p ^ i > n` is `0`. -/
public theorem sum_Ico_div_pow_eq_tsum {p n : ℕ} [Fact p.Prime] :
    (∑ i ∈ Finset.Ico 1 (Nat.log p n + 1), (n / p ^ i : ℕ∞))
      = ∑' k : ℕ, (n / p ^ (k + 1) : ℕ∞) := by
        rw [tsum_eq_sum (s := Finset.range (Nat.log p n))]
        · rw [Finset.sum_Ico_eq_sum_range]
          simp [Nat.add_comm]
        · intro k hk
          have hkn : Nat.log p n ≤ k := by simpa only [Finset.mem_range, not_lt] using hk
          have hz : n < p ^ (k + 1) := by
            by_contra h
            have hlog := Nat.le_log_of_pow_le (Fact.out : p.Prime).one_lt (le_of_not_gt h)
            omega
          simp [Nat.div_eq_of_lt hz]

end

end Nat
