/-
Authors: Yankun Wang
-/

module

public import Mathlib.NumberTheory.SmoothNumbers
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.NumberTheory.PrimeCounting
public import Mathlib.Order.Filter.AtTopBot.Archimedean
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch15.Assumption_15_2_2_SmoothCount

/-!
# Assumption 15.2.2: the smoothness parameter `y = exp[(log p)^{λ + o(1)}]`

Shoup, §15.2 *An algorithm for discrete logarithms*. Algorithm SEDL chooses a smoothness
parameter `y` and a smoothness probability `σ`, the probability that a random element of
`{1, …, p - 1}` is `y`-smooth. Before fixing the final value of `y`, the analysis assumes the
displayed growth

> `y = exp[(log p)^{λ + o(1)}]`   (15.4)

for a constant `λ` with `0 < λ < 1`, and then derives the identity and inequality for `σ`

> `σ = Ψ(y, p - 1)/(p - 1) = Ψ(y, p)/(p - 1) ≥ Ψ(y, p)/p`,

where the second equality uses `y < p`, so that the prime `p` itself is not `y`-smooth.

Translation. The count `Ψ(y, N)` is mathlib's `Nat.smoothNumbersUpTo N y`, owned as
`Ch15.smoothFactorCount` in `Ch15.Assumption_15_2_2_SmoothCount`. The unspecified `o(1)` of (15.4)
is reified as an explicit error sequence `eps` with `eps =o[atTop] 1`: the assumption states that
along a prime family `p` that grows without bound (`Filter.Tendsto p atTop atTop`), the parameter
values are positive (`0 < y i`) and satisfy
`Real.log (y i) = (λ + eps i) · log (log (p i))`, equivalent to the power form
`y i = exp((log (p i)) ^ (λ + eps i))` when `log (p i) > 0`. Clauses (1) and (2) are
stated atomically, matching the source's independent sentences; `σ` is carried as an explicit real
hypothesis equal to the source fraction so that the item is a faithful bookkeeping result that a
downstream item can feed its own probability model into.
-/

public section

namespace Ch15

/-- Assumption 15.2.2 (15.4): the smoothness parameter of Algorithm SEDL satisfies
`y = exp[(log p)^{λ + o(1)}]`, equivalently `log y = (λ + o(1)) · log(log p)`, for a constant `λ`
with `0 < λ < 1`. Formally, along a family `p` of primes growing without bound, `0 < λ < 1`, every
parameter value is positive (`0 < y i`), and there is an error sequence `eps =o[atTop] 1` with
`Real.log (y i) = Real.rpow (Real.log (p i)) (lam + eps i)` for all `i`. -/
def SmoothnessParamAssumption (p : ℕ → ℕ) (y : ℕ → ℝ) (lam : ℝ) : Prop :=
  0 < lam ∧ lam < 1 ∧ (∀ i, (p i).Prime) ∧ Filter.Tendsto p Filter.atTop Filter.atTop ∧
    (∀ i, 0 < y i) ∧
      ∃ eps : ℕ → ℝ, Asymptotics.IsLittleO Filter.atTop eps (fun _ ↦ (1 : ℝ)) ∧
        ∀ i, Real.log (y i) = Real.rpow (Real.log (p i)) (lam + eps i)

/-- Unfolding companion for `SmoothnessParamAssumption`: the assumption is exactly the conjunction
of `0 < λ`, `λ < 1`, primality of the family `p`, divergence of `p`, positivity of the parameter
values, and the existence of an `o(1)` error sequence with
`log (y i) = (lam + eps i) · log (log (p i))`. -/
theorem smoothnessParamAssumption_iff (p : ℕ → ℕ) (y : ℕ → ℝ) (lam : ℝ) :
    SmoothnessParamAssumption p y lam ↔
      0 < lam ∧ lam < 1 ∧ (∀ i, (p i).Prime) ∧ Filter.Tendsto p Filter.atTop Filter.atTop ∧
        (∀ i, 0 < y i) ∧
          ∃ eps : ℕ → ℝ, Asymptotics.IsLittleO Filter.atTop eps (fun _ ↦ (1 : ℝ)) ∧
            ∀ i, Real.log (y i) = Real.rpow (Real.log (p i)) (lam + eps i) :=
  sorry

/-- Projection companion for `SmoothnessParamAssumption`: the constant `λ` is positive. -/
theorem smoothnessParamAssumption_lam_pos {p : ℕ → ℕ} {y : ℕ → ℝ} {lam : ℝ}
    (h : SmoothnessParamAssumption p y lam) : 0 < lam :=
  sorry

/-- Projection companion for `SmoothnessParamAssumption`: the constant `λ` is less than `1`. -/
theorem smoothnessParamAssumption_lam_lt_one {p : ℕ → ℕ} {y : ℕ → ℝ} {lam : ℝ}
    (h : SmoothnessParamAssumption p y lam) : lam < 1 :=
  sorry

/-- Projection companion for `SmoothnessParamAssumption`: every member of the family `p` is
prime. -/
theorem smoothnessParamAssumption_prime_family {p : ℕ → ℕ} {y : ℕ → ℝ} {lam : ℝ}
    (h : SmoothnessParamAssumption p y lam) : ∀ i, (p i).Prime :=
  sorry

/-- Projection companion for `SmoothnessParamAssumption`: the prime family grows without bound. -/
theorem smoothnessParamAssumption_tendsto_prime {p : ℕ → ℕ} {y : ℕ → ℝ} {lam : ℝ}
    (h : SmoothnessParamAssumption p y lam) : Filter.Tendsto p Filter.atTop Filter.atTop :=
  sorry

/-- Projection companion for `SmoothnessParamAssumption`: the parameter values are positive. -/
theorem smoothnessParamAssumption_pos {p : ℕ → ℕ} {y : ℕ → ℝ} {lam : ℝ}
    (h : SmoothnessParamAssumption p y lam) : ∀ i, 0 < y i :=
  sorry

/-- Projection companion for `SmoothnessParamAssumption`: `log (y i)` is `(λ + eps i) · log(log p)`
up to an `o(1)` error, i.e. there is `eps` with `eps =o[atTop] 1` and
`Real.log (y i) = Real.rpow (Real.log (p i)) (lam + eps i)` for all `i`. -/
theorem smoothnessParamAssumption_log_rpow {p : ℕ → ℕ} {y : ℕ → ℝ} {lam : ℝ}
    (h : SmoothnessParamAssumption p y lam) :
    ∃ eps : ℕ → ℝ, Asymptotics.IsLittleO Filter.atTop eps (fun _ ↦ (1 : ℝ)) ∧
      ∀ i, Real.log (y i) = Real.rpow (Real.log (p i)) (lam + eps i) :=
  sorry

/-- Assumption 15.2.2 (1): for a prime `p` with `y < p`, the prime `p` is not `y`-smooth, so it
makes no difference whether the smooth count is taken up to `p - 1` or up to `p`:
`Ψ(y, p - 1) = Ψ(y, p)`. This is the source's second equality,
`Ψ(y, p - 1)/(p - 1) = Ψ(y, p)/(p - 1)`. -/
theorem assumption_15_2_2_sigma_eq_of_not_smooth (y p : ℕ) (hp : p.Prime) (hyp : y < p) :
    smoothFactorCount y (p - 1) = smoothFactorCount y p :=
  sorry

/-- Assumption 15.2.2 (2): if `σ` is the smoothness probability `Ψ(y, p - 1)/(p - 1)` and the
smoothness parameter satisfies `y < p`, then the normalization by `p - 1` may be weakened to
normalization by `p`, `σ ≥ Ψ(y, p)/p`. This is the source's `σ = Ψ(y, p)/(p - 1) ≥ Ψ(y, p)/p`. -/
theorem assumption_15_2_2_sigma_ge_of_not_smooth (σ : ℝ) (y p : ℕ) (hp : p.Prime) (hyp : y < p)
    (hσ : σ = (smoothFactorCount y (p - 1) : ℝ) / ((p : ℝ) - 1)) :
    (smoothFactorCount y p : ℝ) / (p : ℝ) ≤ σ :=
  sorry

end Ch15

end

-- Canonical mathlib owners reused by Assumption 15.2.2: the `y`-smoothness vocabulary and its
-- counting function, its membership characterization, and the asymptotic owners for the
-- unspecified `o(1)` in (15.4).
#check @Nat.smoothNumbers
#check @Nat.smoothNumbersUpTo
#check @Nat.mem_smoothNumbersUpTo
#check @Asymptotics.IsEquivalent
#check @Asymptotics.IsLittleO
#check @Ch15.smoothFactorCount
#check @Ch15.SmoothnessParamAssumption
