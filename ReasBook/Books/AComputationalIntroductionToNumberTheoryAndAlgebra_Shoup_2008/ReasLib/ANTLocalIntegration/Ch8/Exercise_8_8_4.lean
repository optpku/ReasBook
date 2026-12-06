/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Exercise_8_8_4_Mixture
public import Mathlib.Probability.Distributions.Uniform
public import Mathlib.Probability.ProbabilityMassFunction.Basic

/-!
# Exercise 8.8.4 (Exercise 8.61): the hybrid argument for the statistical distance

The source (Exercise 8.61) asks: let `S` be a finite set, `φ : S → {0,1}` a test, `B` a uniformly
distributed bit, and for `b = 0, 1` a random variable `X_b` taking values in `S` that is independent
of `B`. Writing `X_B := X_{B(ω)}(ω)` in terms of the sampled bit, show that

`|P[φ(X_B) = B] - 1/2| = 1/2 * |P[φ(X₀) = 1] - P[φ(X₁) = 1]| ≤ 1/2 * Δ[X₀; X₁]`.

The first clause is the exact hybrid-argument identity: the success probability of the optimal
`{0,1}`-test against a fair coin is `1/2` plus half the signed gap of the two predicate masses. The
second clause is Exercise 8.60's `{0,1}`-test bound against the statistical distance `Δ` of
Definition 8.8.1. Because both quantities depend only on the distributions, the reusable law-level
content lives in `Ch8.Exercise_8_8_4_Mixture`; the theorem below keeps the source's sample space
`Ω`, the random variables `X₀ X₁`, `B`, the test `φ`, and the uniformity/independence setup, and
reads the conclusions through the pushed-forward laws `p.map X_b` and `Δ`.

The independence of `X_b` and `B` is expressed in the discrete form of `PMF.indepPair`: the joint
law of `(X_b, B)` factors as the product of the two marginal laws, i.e. the pair is distributed as
an independent couple drawn from `p.map X_b` and the uniform bit law `p.map B`.
-/

open MeasureTheory ProbabilityTheory ENNReal

public section

universe u v w

namespace ProbabilityTheory

namespace PMF

variable {Ω S : Type u}

/-- `PMF.indepPair p X B` records that the random variables `X : Ω → α` and `B : Ω → β` are
independent under the law `p`, in the discrete form that the joint law of the pair is the product
(monadic bind) of the two marginal laws,
`(p.map X).bind (fun x ↦ (p.map B).map (fun b ↦ (x, b)))`.
This is the reading of the source's hypothesis "`X_b` and `B` are independent" in the chapter's
finite/discrete setting. -/
def indepPair (p : PMF Ω) {α : Type v} {β : Type w} (X : Ω → α) (B : Ω → β) : Prop :=
  p.map (fun ω ↦ (X ω, B ω))
    = (p.map X).bind (fun x ↦ (p.map B).map (fun b ↦ (x, b)))

/-- Exercise 8.8.4 (Exercise 8.61), equality clause: let `S` be a finite set, `φ : S → {0,1}` a
test, `p` the law on the sample space `Ω`, `B` a uniformly distributed bit (`p.map B =
PMF.uniformOfFintype Bool`), and `X₀ X₁ : Ω → S` independent of `B`. With `X_B := X_{B(ω)}(ω)` the
value selected by the sampled bit, the success probability of the test satisfies

`|P[φ(X_B) = B] - 1/2| = 1/2 * |P[φ(X₀) = 1] - P[φ(X₁) = 1]|`. -/
theorem exercise_8_8_4_eq [Fintype Ω] [Fintype S] (p : PMF Ω) (φ : S → Bool) (X₀ X₁ : Ω → S)
    (B : Ω → Bool) (hB : p.map B = PMF.uniformOfFintype Bool) (h0 : indepPair p X₀ B)
    (h1 : indepPair p X₁ B) :
    |p.agreeMass φ (fun ω ↦ bif B ω then X₁ ω else X₀ ω) B - 2⁻¹|
      = 2⁻¹ * |(p.map X₀).phiMass φ - (p.map X₁).phiMass φ| :=
  sorry

/-- Exercise 8.8.4 (Exercise 8.61), inequality clause: under the same setup as the equality clause,
the success probability of the test is within `1/2 * Δ[X₀; X₁]` of a fair coin, where
`Δ[X₀; X₁] = statisticalDistance (p.map X₀) (p.map X₁)` is the statistical distance of
Definition 8.8.1:

`|P[φ(X_B) = B] - 1/2| ≤ 1/2 * Δ[X₀; X₁]`. -/
theorem exercise_8_8_4_le [Fintype Ω] [Fintype S] (p : PMF Ω) (φ : S → Bool) (X₀ X₁ : Ω → S)
    (B : Ω → Bool) (hB : p.map B = PMF.uniformOfFintype Bool) (h0 : indepPair p X₀ B)
    (h1 : indepPair p X₁ B) :
    |p.agreeMass φ (fun ω ↦ bif B ω then X₁ ω else X₀ ω) B - 2⁻¹|
      ≤ 2⁻¹ * (p.map X₀).statisticalDistance (p.map X₁) :=
  sorry

end PMF

end ProbabilityTheory
