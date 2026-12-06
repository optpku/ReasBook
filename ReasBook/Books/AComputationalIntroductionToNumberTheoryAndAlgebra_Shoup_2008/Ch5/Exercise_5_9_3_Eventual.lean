/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch5.Exercise_5_9_3_EulerFactor
public import Mathlib.Analysis.SpecialFunctions.Log.Summable
public import Mathlib.Topology.Algebra.InfiniteSum.Defs

/-!
# Eventual constancy of the local factor `ω(p)`

Shoup, *A Computational Introduction to Number Theory and Algebra*, §5.5.5 ("Sophie Germain
primes"), Exercise 5.26 (item label "Exercise 5.9.3"): the hint for `0 < D < ∞` is that the local
factor `ω(p) = Nat.dicksonOmega a b p` equals `k` for all sufficiently large primes `p`, for a
family of linear forms `a_i * m + b_i` with `a_i > 0` and distinct pairs `(a_i, b_i)`.

This module owns the hint as a separately labeled helper together with the analytic consequences
that turn it into summability of the perturbations `(1 - ω(p) / p) / (1 - 1 / p)^k - 1`. Neither the
hint nor eventual constancy is a hypothesis of the main statement of Exercise 5.9.3.
-/

namespace Nat

@[expose] public section

/-- Exercise 5.9.3 (hint): for a family of linear forms `a_i * m + b_i` with `a_i > 0` and distinct
pairs `(a_i, b_i)`, the local factor `ω(p) = Nat.dicksonOmega a b p` equals `k` for all
sufficiently large primes `p`: every residue `m < p` is then the unique root modulo `p` of one of
the forms, and no two forms share a root modulo a large prime. -/
theorem exists_dicksonOmega_eq_of_prime {k : ℕ} (a : Fin k → ℕ) (b : Fin k → ℤ)
    (hpos : ∀ i, 0 < a i) (hdist : Function.Injective fun i ↦ (a i, b i)) :
    ∃ N : ℕ, ∀ p : ℕ, N ≤ p → Nat.Prime p → dicksonOmega a b p = k :=
  sorry

/-- Under the source hypotheses of Exercise 5.9.3, the Euler factors tend to `1` along the primes:
for any index `ι` ordered with `p → ∞` and a map `π : ι → ℕ` through the primes, the perturbation
`dicksonEulerFactor a b (π p) - 1` tends to `0`. -/
theorem tendsto_dicksonEulerFactor_one_sub {k : ℕ} (a : Fin k → ℕ) (b : Fin k → ℤ)
    (hpos : ∀ i, 0 < a i) (hdist : Function.Injective fun i ↦ (a i, b i))
    (hgood : ∀ p, Nat.Prime p → dicksonOmega a b p < p)
    {ι : Type} [Preorder ι] (π : ι → ℕ) (hπprime : ∀ i, Nat.Prime (π i))
    (hπ : Filter.Tendsto π Filter.atTop Filter.atTop) :
    Filter.Tendsto (fun i : ι ↦ dicksonEulerFactor a b (π i) - 1) Filter.atTop (nhds 0) :=
  sorry

/-- Under the source hypotheses of Exercise 5.9.3, the perturbations of the Euler factors from `1`
are absolutely summable over the primes: `∑' p, ‖dicksonEulerFactor a b p - 1‖ < ∞`. This is the
finiteness input for the multiplicability of the Euler product. -/
theorem summable_dicksonEulerFactor_one_sub {k : ℕ} (a : Fin k → ℕ) (b : Fin k → ℤ)
    (hpos : ∀ i, 0 < a i) (hdist : Function.Injective fun i ↦ (a i, b i))
    (hgood : ∀ p, Nat.Prime p → dicksonOmega a b p < p) :
    Summable (fun p : Nat.Primes ↦ ‖dicksonEulerFactor a b (p : ℕ) - 1‖) :=
  sorry

end

end Nat
