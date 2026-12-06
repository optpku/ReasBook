/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Definition_8_8_1_StatisticalDistance
public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.Probability.Distributions.Uniform
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.ENNReal.Real

/-!
# Mixture laws and the agreement mass for the hybrid argument (Exercise 8.8.4)

The reusable law-level owners behind the book's Exercise 8.61 (Exercise 8.8.4). For a probability
mass function `p` on a finite value set `S` and a `{0,1}`-valued test `φ : S → Bool`, the *predicate
mass* `PMF.phiMass p φ = ∑_{s : φ s = true} p s` reads the source's `P[φ(X) = 1]` as a real number.

For two laws `p q : PMF S` on the same finite value set, the *half mixture* `PMF.halfMix p q` is the
law of a value selected by an unbiased coin: with probability `1/2` it is drawn from `p` and with
probability `1/2` from `q`. It is built concretely as the `PMF.bind` of the uniform law on `Bool`,
which keeps the data side explicit and free of normalization obligations. The *mix agreement*
`PMF.mixAgreement p q φ = (phiMass p φ + (1 - phiMass q φ)) / 2` is the law-level reading of the
source's `P[φ(X_B) = B]`, the optimal `{0,1}`-test success probability for distinguishing `p` from
`q`.

The two reusable laws of the hybrid argument are stated here at this law level, because the source
quantity depends only on the distributions:

* `PMF.abs_mixAgreement_sub_half`: the exact identity
  `|mixAgreement p q φ - 1/2| = 1/2 * |phiMass p φ - phiMass q φ|`;
* `PMF.mixAgreement_statisticalDistance_bound`: the `{0,1}`-test bound
  `|mixAgreement p q φ - 1/2| ≤ 1/2 * statisticalDistance p q`,
  together with the underlying single-test estimate
  `PMF.phiMass_sub_le_statisticalDistance`.

All quantities here are honest `ℝ`- or `PMF`-valued data computed from the inputs; only the
companion laws are proof obligations. The sample-space reading of `P[φ(X_B) = B]` is
`PMF.agreeMass`, whose bridge to `PMF.mixAgreement` under independence and a uniform bit is the
source-facing content of the exercise. These primitive owners are imported directly by
`Ch8/Exercise_8_8_4.lean` and by later §8.8/§8.9 hybrid-argument consumers.
-/

open MeasureTheory ProbabilityTheory ENNReal

public section

universe u v

namespace ProbabilityTheory

namespace PMF

variable {S : Type u}

/-- `PMF.phiMass p φ` is the predicate mass `P[φ(X) = 1] = ∑_{s : φ s = true} p s` of a probability
mass function `p` on a finite value set `S` against a `{0,1}`-valued test `φ : S → Bool`, read as a
real number. It is the concrete data owner of the source's `P[φ(X_b) = 1]`. -/
noncomputable def phiMass [Fintype S] (p : PMF S) (φ : S → Bool) : ℝ :=
  ∑ s with φ s = true, (p s).toReal

/-- Defining formula for `PMF.phiMass`: it is the finite sum `∑_{s : φ s = true} p s` of the point
masses of `p` over the `φ`-fiber of `true`. -/
theorem phiMass_def [Fintype S] (p : PMF S) (φ : S → Bool) :
    p.phiMass φ = ∑ s with φ s = true, (p s).toReal :=
  sorry

/-- Two probability mass functions `p q` on a finite value set agree on the `{0,1}`-test `φ` to
within their statistical distance: `|p.phiMass φ - q.phiMass φ| ≤ Δ[p; q]`. This is the reusable
single-`{0,1}`-test estimate underlying the bound of Exercise 8.8.4. -/
theorem phiMass_sub_le_statisticalDistance [Fintype S] (p q : PMF S) (φ : S → Bool) :
    |p.phiMass φ - q.phiMass φ| ≤ p.statisticalDistance q :=
  sorry

/-- `PMF.halfMix p q` is the half mixture of two probability mass functions `p q` on the same type
`S`: the law of a sample drawn from `p` with probability `1/2` and from `q` with probability `1/2`,
built as the `PMF.bind` of the uniform law on `Bool`. It is the concrete data owner of the law of
the source's mixture variable `X_B`. -/
noncomputable def halfMix (p q : PMF S) : PMF S :=
  (PMF.uniformOfFintype Bool).bind (fun b => bif b then q else p)

/-- Point-mass formula for `PMF.halfMix`: every value carries the average `2⁻¹ * (p s + q s)` of the
two point masses, since the mixture weighs `p` and `q` with probability `1/2` each. -/
theorem halfMix_apply [Fintype S] (p q : PMF S) (s : S) :
    (p.halfMix q) s = 2⁻¹ * (p s + q s) :=
  sorry

/-- The half mixture is symmetric in its two arguments: `halfMix p q = halfMix q p`. -/
theorem halfMix_comm (p q : PMF S) : p.halfMix q = q.halfMix p :=
  sorry

/-- `PMF.mixAgreement p q φ` is the law-level reading of the source's `P[φ(X_B) = B]`, the success
probability of the optimal `{0,1}`-test `φ` distinguishing the half mixture `p.halfMix q` from an
unbiased coin: `(phiMass p φ + (1 - phiMass q φ)) / 2`, where the two summands are the coin outcomes
`B = 0` and `B = 1`. It is the concrete data owner of the source's left-hand side. -/
noncomputable def mixAgreement [Fintype S] (p q : PMF S) (φ : S → Bool) : ℝ :=
  (p.phiMass φ + (1 - q.phiMass φ)) / 2

/-- Defining formula for `PMF.mixAgreement`: it is `(phiMass p φ + (1 - phiMass q φ)) / 2`, the
average of the `φ`-mass of `p` and the `(1 - φ)`-mass of `q`. -/
theorem mixAgreement_def [Fintype S] (p q : PMF S) (φ : S → Bool) :
    p.mixAgreement q φ = (p.phiMass φ + (1 - q.phiMass φ)) / 2 :=
  sorry

/-- Hybrid-argument identity: the bias of the optimal `{0,1}`-test for the half mixture equals half
the deviation of the two predicate masses,
`|mixAgreement p q φ - 1/2| = 1/2 * |phiMass p φ - phiMass q φ|`. This is the law-level form of the
source's equality clause. -/
theorem abs_mixAgreement_sub_half [Fintype S] (p q : PMF S) (φ : S → Bool) :
    |p.mixAgreement q φ - 2⁻¹| = 2⁻¹ * |p.phiMass φ - q.phiMass φ| :=
  sorry

/-- `{0,1}`-test bound for the half mixture: the bias of the optimal `{0,1}`-test against a fair
coin is at most half the statistical distance of the two laws,
`|mixAgreement p q φ - 1/2| ≤ 1/2 * Δ[p; q]`. This is the law-level form of the source's inequality
clause. -/
theorem mixAgreement_statisticalDistance_bound [Fintype S] (p q : PMF S) (φ : S → Bool) :
    |p.mixAgreement q φ - 2⁻¹| ≤ 2⁻¹ * p.statisticalDistance q :=
  sorry

/-- `PMF.agreeMass p φ X B` is the sample-space reading of `P[φ(X_B) = B]`: the probability that the
`{0,1}`-test `φ` applied to the value `X` agrees with the bit `B`, under the joint law `p` of the
pair `(X, B)` on a finite sample space `Ω`. It is the concrete data owner of the source's
left-hand side before passing to the laws of `X` and `B`. -/
noncomputable def agreeMass [Fintype S] [Fintype Ω] (p : PMF Ω) (φ : S → Bool) (X : Ω → S)
    (B : Ω → Bool) : ℝ :=
  ((p.map (fun ω => (φ (X ω), B ω))).phiMass (fun z => z.1 = z.2))

/-- Bridge from the sample space to the law level: if the bit `B` is uniform on `Bool` and is
independent of each `X_b`, then the agreement mass `P[φ(X_B) = B]` of Exercise 8.8.4 equals the
law-level `mixAgreement` of the pushed-forward laws `p.map X₀` and `p.map X₁`. -/
theorem agreeMass_eq_mixAgreement [Fintype S] [Fintype Ω] {p : PMF Ω} {φ : S → Bool}
    {X₀ X₁ : Ω → S} {B : Ω → Bool} (hB : p.map B = PMF.uniformOfFintype Bool)
    (h0 : p.map (fun ω => (X₀ ω, B ω))
      = (p.map X₀).bind (fun x => (p.map B).map (fun b => (x, b))))
    (h1 : p.map (fun ω => (X₁ ω, B ω))
      = (p.map X₁).bind (fun x => (p.map B).map (fun b => (x, b)))) :
    p.agreeMass φ (fun ω => bif B ω then X₁ ω else X₀ ω) B
      = (p.map X₀).mixAgreement (p.map X₁) φ :=
  sorry

end PMF

end ProbabilityTheory
