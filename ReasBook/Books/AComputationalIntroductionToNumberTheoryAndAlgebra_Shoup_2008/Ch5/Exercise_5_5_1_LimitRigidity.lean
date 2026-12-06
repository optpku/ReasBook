/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch5.Example_5_10_1
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch5.Exercise_5_3_7_AsymptoticRigidity
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Topology.Separation.Hausdorff

/-!
# Limit rigidity for `π(x) / (x / log x)`

Reusable core of Shoup Exercise 5.5.1: if the ratio `π(x) / (x / log x)`, written over the
chapter's `Nat.primeCountingReal` and `Nat.expectedPrimeCount`, tends to a real limit `A`, then that
limit is `1`. The argument combines the asymptotic rigidity
`Nat.IsEquivalent_primeCountingReal` of Exercise 5.3.7 with uniqueness of limits in `ℝ`; the
existence of the limit (the prime number theorem, Theorem 5.5.1) is *not* asserted here.
-/

@[expose] public section

open Filter
open scoped Asymptotics Topology

namespace Nat

/-- Limit rigidity for the prime-counting ratio: if `π(x) / (x / log x)` tends to `A` as `x → ∞`,
where `π` is `Nat.primeCountingReal` and `x / log x` is `Nat.expectedPrimeCount`, then `A = 1`. -/
theorem tendsto_primeCountingReal_div_expectedPrimeCount_eq_one (A : ℝ)
    (h : Tendsto (fun x : ℝ ↦ (primeCountingReal x : ℝ) / expectedPrimeCount x) atTop (𝓝 A)) :
    A = 1 :=
  sorry

/-- Bridge form of the limit rigidity: if `π` is asymptotically equivalent to `c * (x / log x)`
for a nonzero constant `c` and the ratio `π(x) / (c * (x / log x))` tends to `A`, then `A = 1`.
This displays the compatibility of the Exercise 5.3.7 constant rigidity with the limit reading of
asymptotic equivalence. The hypothesis `c ≠ 0` is necessary: at `c = 0` the equivalence is
vacuous and the ratio hypothesis carries no information about `A`. -/
theorem tendsto_div_mul_expectedPrimeCount_eq_one_of_isEquivalent (c A : ℝ)
    (hc : c ≠ 0)
    (h_equiv : (fun x : ℝ ↦ (primeCountingReal x : ℝ)) ~[atTop]
      (fun x : ℝ ↦ c * expectedPrimeCount x))
    (h_ratio : Tendsto
      (fun x : ℝ ↦ (primeCountingReal x : ℝ) / (c * expectedPrimeCount x)) atTop (𝓝 A)) :
    A = 1 :=
  sorry

/-- The ratio-limit form of `π ∼ c * (x / log x)`: if the quotient tends to `1` along `atTop`, then
`π` is asymptotically equivalent to `c * (x / log x)`. The eventual-nonvanishing hypothesis on the
right-hand side and `c ≠ 0` are explicit, as required by
`Asymptotics.isEquivalent_iff_tendsto_one`; at `c = 0` the quotient hypothesis is unsatisfiable. -/
theorem isEquivalent_mul_expectedPrimeCount_of_tendsto_ratio (c : ℝ)
    (hc : c ≠ 0)
    (h_ne : ∀ᶠ x : ℝ in atTop, c * expectedPrimeCount x ≠ 0)
    (h : Tendsto (fun x : ℝ ↦ (primeCountingReal x : ℝ) / (c * expectedPrimeCount x)) atTop (𝓝 1)) :
    (fun x : ℝ ↦ (primeCountingReal x : ℝ)) ~[atTop]
      (fun x : ℝ ↦ c * expectedPrimeCount x) :=
  sorry

end Nat
