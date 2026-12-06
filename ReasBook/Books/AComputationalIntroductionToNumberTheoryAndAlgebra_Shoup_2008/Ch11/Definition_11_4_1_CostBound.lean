/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch11.Definition_11_4_1_ChineseRemainderLog
public import Mathlib.Data.Nat.Size

/-!
# The running-time budget `q^{1/2} · len(p)^{O(1)}` of Definition 11.4.1

Source (Shoup, §11.2.4): with `p - 1 = ∏ᵢ qᵢ^{eᵢ}`, `γ` a generator of `Z_p^*`, the
algorithm "Algorithm RDL + Chinese remainder theorem" recovers `x = log_γ α` in time bounded by
`q^{1/2} · len(p)^{O(1)}`, where `q := max{q₁,…,q_r}`.

This module owns the explicit elementary-operation budget `DiscreteLog.crtCostBound`, the
repository's `len` owner `Nat.size`, and the analogue `DiscreteLog.sqrtCost` for the square-root
budget `√m · len(p)^k` used by the per-prime-power step.

Statements only; every deferred proof body is exactly `:= sorry`.
-/

@[expose] public section

namespace DiscreteLog

/-- The source's budget `q^{1/2} · len(p)^{O(1)}` with `len = Nat.size`: for `p - 1` with largest
prime divisor `q = DiscreteLog.qMax p`, the `k`-th power of `len(p)` pins down the unspecified
`O(1)` exponent as a concrete polynomial factor, and `q^{1/2}` is read as `Nat.sqrt (qMax p)`.
In the degenerate case `p = 2` (`qMax 2 = 0`) the bound is `0`. -/
noncomputable def crtCostBound (p k : ℕ) : ℕ :=
  Nat.sqrt (qMax p) * Nat.size p ^ k

/-- Defining equation of `crtCostBound`. -/
theorem crtCostBound_eq (p k : ℕ) :
    crtCostBound p k = Nat.sqrt (qMax p) * Nat.size p ^ k :=
  rfl

/-- Monotonicity of `crtCostBound` in the `O(1)` exponent `k`: if `k₁ ≤ k₂` then
`crtCostBound p k₁ ≤ crtCostBound p k₂`. -/
theorem crtCostBound_mono_k (p : ℕ) {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) :
    crtCostBound p k₁ ≤ crtCostBound p k₂ :=
  sorry

/-- The square-root budget `√m · len(p)^k` of one order-`m` discrete-log search (the
per-prime-power step of Algorithm RDL, where `m = qᵢ^{eᵢ} ≤ q`). -/
def sqrtCost (p m k : ℕ) : ℕ :=
  Nat.sqrt m * Nat.size p ^ k

/-- Defining equation of `sqrtCost`. -/
theorem sqrtCost_eq (p m k : ℕ) :
    sqrtCost p m k = Nat.sqrt m * Nat.size p ^ k :=
  rfl

/-- Monotonicity of `sqrtCost` in the searched order `m`: a search over an order `m₁ ≤ m₂`
costs at most the search over `m₂` with the same `O(1)` exponent. -/
theorem sqrtCost_mono_order (p : ℕ) {m₁ m₂ k : ℕ} (h : m₁ ≤ m₂) :
    sqrtCost p m₁ k ≤ sqrtCost p m₂ k :=
  sorry

/-- The elementary-operation count of the Chinese-remainder recombination step of Definition
11.4.1: the `√(qMax p)` order-`q` search of Algorithm RDL is charged by `Nat.sqrt (qMax p)`, and for
each of the `r` prime power moduli `qᵢ^{eᵢ} = crtModuli p qᵢ` of `p - 1` the CRT combination
`Nat.chineseRemainderOfFinset` performs `k + 2` word operations, each on integers below `p` and so
charged `Nat.size p = len(p)`. With `r = ((p - 1).factorization.support).card` the count is
`r * √(qMax p) * len(p)^(k+2)`; the source's `O(1)` factor is the fixed corpus of `k + 2` word
operations per modulus. The combinatorial `r ≤ len(p)^(k+1)` bound on the number of prime factors is
an input hypothesis `hcard` of the cost theorem, not a hidden choice inside this count. -/
noncomputable def crtOpCost (p k : ℕ) : ℕ :=
  (p - 1).factorization.support.card * Nat.sqrt (qMax p) * Nat.size p ^ (k + 2)

/-- Defining equation of `crtOpCost`: the recombination count is
`r * √(qMax p) * len(p)^(k+2)` with `r = ((p - 1).factorization.support).card`. -/
theorem crtOpCost_eq (p k : ℕ) :
    crtOpCost p k = (p - 1).factorization.support.card * Nat.sqrt (qMax p)
      * Nat.size p ^ (k + 2) :=
  rfl

/-- The recombination count never exceeds `len(p)^(k+1)` times the budget
`crtCostBound p (k + 2)`: the maximality of `qMax p` over the prime divisors `qᵢ` of `p - 1`
(`qMax_le_of_mem_factorization`) makes each per-prime-power search cost at most the order-`q` search
of `√(qMax p)`, and the binomial-count hypothesis `hcard` is the only combinatorial input. -/
theorem crtOpCost_le_card_mul_crtCostBound (p k : ℕ)
    (hcard : (p - 1).factorization.support.card ≤ Nat.size p ^ (k + 1)) :
    crtOpCost p k ≤ Nat.size p ^ (k + 1) * crtCostBound p (k + 2) :=
  sorry

end DiscreteLog

end
