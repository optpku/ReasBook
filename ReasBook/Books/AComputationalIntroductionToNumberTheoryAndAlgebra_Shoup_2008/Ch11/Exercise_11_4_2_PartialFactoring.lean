/-
Authors: Yankun Wang
-/

module

public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Nat.Size
public import Mathlib.Data.ZMod.Basic

/-!
# The partial-factorization quantity `Q_p(y)` and cost model (foundation for Exercise 11.4.2)

Source (Shoup, §11.2.4, Exercise 11.13): let `p` be a prime with prime factorization
`p - 1 = q₁^{e₁} ⋯ q_r^{e_r}`, let `γ` be a generator of `Z_p^*`, let `y` be a positive number, and
let `Q_p(y)` be the product of all the prime powers `qᵢ^{eᵢ}` with `qᵢ ≤ y`. The exercise asks to
compute `x := log_γ α` in time `(y^{1/2} + (x̂ / Q_p(y))^{1/2}) · len(p)^{O(1)}`.

This module owns the reusable primitive data of the item: the explicit natural-number datum
`DiscreteLog.Qp p y` (the source's `Q_p(y)`), its defining equation, its divisibility specification
`Qp p y ∣ p - 1`, its positivity, and the explicit elementary-operation budget
`DiscreteLog.costBound` behind the source's `len(p)^{O(1)}` cost. The input-indexed cost model
`DiscreteLog.PartialFactoringInput` and `DiscreteLog.Algorithm` is owned by the sibling
`Ch11.Exercise_11_4_2_CostModel`. The carrier of the prime factorization
`p - 1 = ∏ qᵢ^{eᵢ}` is mathlib's canonical `Nat.factorization (p - 1) : ℕ →₀ ℕ`.

The data (`Qp`, `costBound`, the `opCost` field) is concrete `ℕ` arithmetic; only the `Prop`-valued
specification lemmas are deferred. Statements only; every proof body is `:= sorry`.
-/

@[expose] public section

namespace DiscreteLog

/-- The source quantity `Q_p(y)`: the product of all the prime powers `q ^ e` in the prime
factorization of `p - 1` (`Nat.factorization (p - 1)`) whose prime `q` satisfies `q ≤ y`. This is
explicit `ℕ`-valued data; no existence or choice is involved. -/
def Qp (p y : ℕ) : ℕ :=
  ∏ q ∈ (p - 1).factorization.support.filter (fun q => q ≤ y), q ^ (p - 1).factorization q

/-- Defining equation of `Qp`: `Qp p y` is the `Finset` product over the primes `q ≤ y` dividing
`p - 1` of `q ^ (p - 1).factorization q`, i.e. the source's product of the prime powers `qᵢ ^{eᵢ}`
with `qᵢ ≤ y`. -/
theorem Qp_eq_prod (p y : ℕ) :
    Qp p y
      = ∏ q ∈ (p - 1).factorization.support.filter (fun q => q ≤ y),
          q ^ (p - 1).factorization q :=
  rfl

/-- The source's small-prime part divides `p - 1`: `Qp p y ∣ p - 1`. This is the property that the
11.14 quantity `Q'ₚ(y) = ∏_{qᵢ ≤ y} qᵢ` satisfies `Q'ₚ(y) ∣ Qp p y`, since each retained prime power
concerns a prime divisor of `p - 1`. -/
theorem Qp_dvd {p y : ℕ} (hp : 2 ≤ p) :
    Qp p y ∣ p - 1 :=
  sorry

/-- `Qp p y` is positive (for `y ≥ 2`), so the residual range `x̂ / Qp p y` of the source is a
genuine quotient rather than a degenerate division by zero. -/
theorem Qp_pos {p y : ℕ} (hy : 2 ≤ y) :
    0 < Qp p y :=
  sorry

/-- The explicit elementary-operation budget behind the source's `len(p)^{O(1)}` factor, expressed
with the repository's `len` owner `Nat.size` and the source's two square-root search terms. The
`k`-th power of `len(p)` pins down the unspecified `O(1)` exponent as a concrete polynomial factor;
the dominant terms `√y` (baby-step/giant-step inside the `≤ y` part) and `√(x̂ / Qp p y)`
(square-root search over the residual range) are the source's `y^{1/2} + (x̂ / Q_p(y))^{1/2}`. -/
def costBound (p y xHat : ℕ) (k : ℕ) : ℕ :=
  (Nat.sqrt y + Nat.sqrt (xHat / Qp p y)) * Nat.size p ^ k

/-- Defining equation of the cost datum: `costBound p y xHat k` is the source's
`(y^{1/2} + (x̂ / Q_p(y))^{1/2}) · len(p)^{O(1)}` with the exponent fixed at `k` and `len` the
repository's `Nat.size`. -/
theorem costBound_eq (p y xHat k : ℕ) :
    costBound p y xHat k
      = (Nat.sqrt y + Nat.sqrt (xHat / Qp p y)) * Nat.size p ^ k :=
  rfl

/- The cost-model layer of Exercise 11.4.2 (`DiscreteLog.PartialFactoringInput` and
`DiscreteLog.Algorithm`) is owned by the sibling module `Ch11.Exercise_11_4_2_CostModel`; this
file only keeps the `Qp`/`costBound` primitives. -/
