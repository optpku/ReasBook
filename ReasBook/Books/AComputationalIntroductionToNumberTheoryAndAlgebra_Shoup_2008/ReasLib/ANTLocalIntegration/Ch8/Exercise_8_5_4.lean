/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Exercise_8_5_4_Asymptotics
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.UniformOn
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Exercise 8.5.4 — the mean divisor count over `{1, …, m}`

Source (Shoup §8.5, the exercise labelled `Exercise 8.5.4`, numbered 8.33 in the source prose): for
each positive integer `n`, let `τ(n)` denote the number of positive divisors of `n`. Suppose `N` is
uniformly distributed over `{1, …, m}`. Show that `E[τ(N)] = log m + O(1)`.

The source's `τ` is the project's `Nat.tau` (mathlib's `ArithmeticFunction.sigma 0`), and the finite
average `Nat.meanTau m = m⁻¹ · ∑_{k=1}^{m} τ(k)` is the expectation of a variable uniformly
distributed over `{1, …, m}`. The asymptotic claim is the core owner `Nat.meanTau_isBigO_log` in
`Ch8.Exercise_8_5_4_Asymptotics`; the labeled entry below restates it as the source's
`E[τ(N)] = log m + O(1)`, and `tau_expectation_uniform` is the bridge from the probability reading
`E[τ(N)] = ∫ τ(N) ∂μ` to that finite average.
-/

open MeasureTheory ProbabilityTheory Finset Filter
open scoped ProbabilityTheory

@[expose] public section

universe u

/-- Exercise 8.5.4 (1): if `N` is uniformly distributed over `{1, …, m}`, then
`E[τ(N)] = log m + O(1)` as `m → ∞`, where `τ` is the number of positive divisors. In the
finite-average reading this is `(fun m ↦ Nat.meanTau m - Real.log m) =O[atTop] (fun _ ↦ (1 : ℝ))`,
the average-order statement that the mean divisor count over `{1, …, m}` is `log m` up to a bounded
additive error. -/
theorem tau_mean_isBigO_log :
    (fun m : ℕ ↦ Nat.meanTau m - Real.log m) =O[atTop] (fun _ : ℕ ↦ (1 : ℝ)) :=
  sorry

/-- Exercise 8.5.4 (2): the expectation reading of (1). If `N : Ω → ℕ` is uniformly distributed
over `{1, …, m}` under a probability measure `μ`, i.e. `HasLaw N (uniformOn ({1, …, m} : Set ℕ)) μ`
with `m ≥ 1`, then `E[τ(N)] = ∫ ω, τ(N ω) ∂μ` equals the finite average `Nat.meanTau m`, and hence
`E[τ(N)] = log m + O(1)`. This bridges the source's probabilistic expectation to
`Nat.meanTau_isBigO_log`. -/
theorem tau_expectation_uniform {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (m : ℕ) (hm : 1 ≤ m) {N : Ω → ℕ}
    (hN : HasLaw N (uniformOn ((Finset.Icc 1 m : Finset ℕ) : Set ℕ)) μ) :
    ∫ ω, (Nat.tau (N ω) : ℝ) ∂μ = Nat.meanTau m :=
  sorry

end

/-! Canonical mathlib/project owners reused by this item:
* `Nat.tau` (with `Nat.tau_eq_sigma_zero`) owns the source's `τ(n)`, identified with the canonical
  divisor count `ArithmeticFunction.sigma 0` and its closed form `#n.divisors`;
* `ProbabilityTheory.uniformOn` owns the uniform law on `{1, …, m}`;
* `ProbabilityTheory.HasLaw` owns `N ~ uniformOn {1, …, m}`;
* `Asymptotics.IsBigO` (written `=O[atTop]`, with the bound already `1`, equivalently
  `Asymptotics.IsBigOWith 1 1`) owns the `O(1)` reading of the asymptotic claim;
* `Real.log` owns the source's `log m`;
* `Finset.Icc` owns the source's range `{1, …, m}`. -/
#check @Nat.tau
#check @Nat.tau_eq_sigma_zero
#check @ArithmeticFunction.sigma
#check @ArithmeticFunction.sigma_zero_apply
#check @Nat.card_divisors
#check @Asymptotics.IsBigO
#check @Asymptotics.IsBigOWith
#check @ProbabilityTheory.uniformOn
#check @ProbabilityTheory.HasLaw
#check @Real.log
