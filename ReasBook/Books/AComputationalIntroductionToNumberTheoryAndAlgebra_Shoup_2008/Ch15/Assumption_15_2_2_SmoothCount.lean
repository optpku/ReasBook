/-
Authors: Yankun Wang
-/

module

public import Mathlib.NumberTheory.SmoothNumbers
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Data.Nat.Factors

/-!
# Smooth-number count `Ψ(y, N)`

The reusable smoothness count `Ch15.smoothFactorCount` of Shoup §15.2, together with the atomic
smoothness facts that feed the `σ` identity and inequality of Assumption 15.2.2 and the smoothness
probability estimates of §15.3.
-/

public section

namespace Ch15

/-- The smoothness count `Ψ(y, N)`: the number of `y`-smooth positive integers up to and including
`N`, i.e. `#(Nat.smoothNumbersUpTo N y)`. This is the source's `Ψ(y, p - 1)` and `Ψ(y, p)`. -/
def smoothFactorCount (y N : ℕ) : ℕ := (Nat.smoothNumbersUpTo N y).card

/-- The source's smoothness count `Ψ(y, N)` of §15.1: the number of positive integers up to `N`
all of whose prime divisors are at most the natural bound `y` (note the non-strict comparison,
unlike the strict bound inside `Nat.smoothNumbers`). -/
def smoothCount (y N : ℕ) : ℕ :=
  ((Finset.Icc 1 N).filter (fun m ↦ ∀ p ∈ m.primeFactors, p ≤ y)).card

/-- Spec companion for `smoothCount`: the source's `Ψ(y, N)` agrees with the strict-bound count
`smoothFactorCount (y + 1) N`, because `p ≤ y ↔ p < y + 1`. -/
theorem smoothCount_eq_smoothFactorCount_succ (y N : ℕ) :
    smoothCount y N = smoothFactorCount (y + 1) N :=
  by
    unfold smoothCount smoothFactorCount
    congr 1
    ext m
    rw [Finset.mem_filter, Finset.mem_Icc, Nat.mem_smoothNumbersUpTo, Nat.mem_smoothNumbers]
    simp only [← Nat.toFinset_factors, List.mem_toFinset, Nat.lt_succ_iff]
    constructor
    · rintro ⟨⟨hpos, hle⟩, hprime⟩
      exact ⟨hle, by omega, hprime⟩
    · rintro ⟨hle, hpos, hprime⟩
      exact ⟨⟨by omega, hle⟩, hprime⟩

/-- Defining companion for `smoothFactorCount`: the count is the cardinality of the `y`-smooth
numbers up to `N`. -/
theorem smoothFactorCount_def (y N : ℕ) :
    smoothFactorCount y N = (Nat.smoothNumbersUpTo N y).card :=
  sorry

/-- The smoothness count `Ψ(y, N) = #(smoothNumbersUpTo N y)` is at most `N`, since the `y`-smooth
numbers up to `N` are the elements of `Finset.range (N + 1)` that are `y`-smooth. -/
theorem smoothFactorCount_le (y N : ℕ) : smoothFactorCount y N ≤ N :=
  sorry

/-- A prime `p` is not `y`-smooth once `y ≤ p`: its own prime factor is not strictly below the
smoothness bound. This is the source's "`p` is not `y`-smooth" step behind the second equality. -/
theorem prime_notMem_smoothNumbers_of_le {p k : ℕ} (hp : p.Prime) (hk : k ≤ p) :
    p ∉ Nat.smoothNumbers k :=
  sorry

/-- The smooth count is monotone in the bound: if `N ≤ p` then `Ψ(y, N) ≤ Ψ(y, p)`. Used to build
the `y < p` stability clause for `Ψ` and its `σ` corollaries. -/
theorem smoothFactorCount_mono {y N p : ℕ} (h : N ≤ p) :
    smoothFactorCount y N ≤ smoothFactorCount y p :=
  sorry

end Ch15

end
