/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch5.Exercise_5_9_3_EulerFactor
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch5.Exercise_5_9_3_Eventual

/-!
# Exercise 5.9.3: the Dickson density constant lies in `(0, ∞)`

Shoup, *A Computational Introduction to Number Theory and Algebra*, §5.5.5 ("Sophie Germain
primes"), Exercise 5.26 (item label "Exercise 5.9.3"): the quantity `D` of Conjecture 5.25 (item
label "Conjecture 5.9.2") satisfies `0 < D < ∞`. The hint is to show first that the local factor
`ω(p)` equals `k` for all sufficiently large primes `p`.

`D` is the Euler product `∏_p (1 - ω(p) / p) / (1 - 1 / p)^k` over all primes `p`, with local
factor `ω(p) = Nat.dicksonOmega a b p`. The named owners live in the sibling foundation modules
`Ch5.Exercise_5_9_3_EulerFactor` (`Nat.dicksonEulerFactor`, `Nat.dicksonEulerProduct`) and
`Ch5.Exercise_5_9_3_Eventual` (the hint). Positivity is the strict inequality
`0 < Nat.dicksonEulerProduct a b`; for a `tprod`, a strictly positive value already entails
`Multipliable`, but that finiteness clause is proved separately as `Multipliable` of the same
Euler-factor family, and the component (1) theorem does not assume it.
-/

namespace Nat

@[expose] public section

/-- For admissible families the Euler product is strictly positive. -/
theorem dicksonEulerProduct_pos {k : ℕ} (hk : 0 < k) (a : Fin k → ℕ) (b : Fin k → ℤ)
    (hpos : ∀ i, 0 < a i) (hdist : Function.Injective fun i ↦ (a i, b i))
    (hgood : ∀ p, Nat.Prime p → dicksonOmega a b p < p) :
    0 < dicksonEulerProduct a b :=
  sorry

/-- Exercise 5.9.3 (2): the Dickson density constant `D` is finite, i.e. the Euler product
`∏_p (1 - ω(p) / p) / (1 - 1 / p)^k` converges to a value in `ℝ`; this is exactly the
multiplicability of the Euler-factor family of `Nat.dicksonEulerProduct` over `Nat.Primes`. -/
theorem dicksonEulerProduct_multipliable {k : ℕ} (a : Fin k → ℕ) (b : Fin k → ℤ)
    (hpos : ∀ i, 0 < a i) (hdist : Function.Injective fun i ↦ (a i, b i))
    (hgood : ∀ p, Nat.Prime p → dicksonOmega a b p < p) :
    Multipliable fun p : Nat.Primes ↦ dicksonEulerFactor a b (p : ℕ) :=
  sorry

/-- All factors for an empty family equal one. -/
theorem dicksonEulerProduct_zero_eq (a : Fin 0 → ℕ) (b : Fin 0 → ℤ) :
    dicksonEulerProduct a b = 1 :=
  sorry

/-- Companion of Exercise 5.9.3 (1) at the project's `tsum` surface: under the same source
hypotheses, the nonempty-family side condition `hk : 0 < k` (for `k = 0` the `tsum` summand is
constantly `1` and no `hmul` can hold), and the explicit multiplicability hypothesis `hmul` of the
concrete Euler-factor family, the singular series `Nat.dicksonSingularSeries a b` used by
Conjecture 5.9.2 is strictly positive. This goes through component (2), the bridge
`Nat.dicksonSingularSeries_eq_dicksonEulerProduct`, and component (1); the multiplicability
hypothesis is not available unconditionally because the `tsum` summands tend to `1`. -/
theorem dicksonSingularSeries_pos {k : ℕ} (hk : 0 < k) (a : Fin k → ℕ) (b : Fin k → ℤ)
    (hpos : ∀ i, 0 < a i) (hdist : Function.Injective fun i ↦ (a i, b i))
    (hgood : ∀ p, Nat.Prime p → dicksonOmega a b p < p)
    (hmul : Multipliable fun p : Nat.Primes ↦ dicksonEulerFactor a b (p : ℕ)) :
    0 < dicksonSingularSeries a b :=
  sorry

/-- Companion of Exercise 5.9.3 (1) and (2) in the canonical `HasProd` form: under the source
hypotheses and the nonempty-family side condition `hk : 0 < k` (for `k = 0` the product is
constantly `1` and has no positive product value), the Euler-factor family of
`Nat.dicksonEulerProduct` has a positive product value `D`, so the infinite product
`∏_p (1 - ω(p) / p) / (1 - 1 / p)^k` converges to a strictly positive real number. This does not
assume `HasProd`; it produces a value `d` with `HasProd` and `0 < d`. -/
theorem dicksonEulerProduct_hasProd {k : ℕ} (hk : 0 < k) (a : Fin k → ℕ) (b : Fin k → ℤ)
    (hpos : ∀ i, 0 < a i) (hdist : Function.Injective fun i ↦ (a i, b i))
    (hgood : ∀ p, Nat.Prime p → dicksonOmega a b p < p) :
    ∃ d : ℝ, HasProd (fun p : Nat.Primes ↦ dicksonEulerFactor a b (p : ℕ)) d ∧ 0 < d :=
  sorry

end

end Nat
