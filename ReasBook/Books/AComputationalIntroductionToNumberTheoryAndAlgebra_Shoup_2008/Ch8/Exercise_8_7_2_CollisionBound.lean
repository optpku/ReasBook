/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.Combinatorics.HashFamily
public import Mathlib.Probability.UniformOn
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.MeasureTheory.Measure.Prod

/-!
# Collision probability of an almost universal hash family

An `ε`-almost universal family `Φ : R → S → T` over a finite key set `R` collides on a random
input pair `(X, X')` at most as often as the pair itself collides, up to `ε`:

`P[Φ (H ω) (X ω) = Φ (H ω) (X' ω)] ≤ P[X ω = X' ω] + ε`,

whenever the key `H` is uniform on `R` and independent of the pair `(X, X')`.

The reusable core `collisionProbability_le_add` is stated directly on the joint law of
`(H, X, X')`: a probability measure `μ` on `R × S × S` whose first marginal is uniform on `R`,
whose second marginal is exchangeable (`X` and `X'` have the same law), and which is the product
of the two marginals (independence of `H` and `(X, X')`).
-/

open MeasureTheory ProbabilityTheory

public section

universe uR uS uT

namespace HashFamily

variable {R : Type uR} {S : Type uS} {T : Type uT}
  [Fintype R] [DecidableEq T] [MeasurableSpace R] [MeasurableSpace S]
  [MeasurableSingletonClass R]

/-- Collision bound for an `ε`-almost universal hash family under a uniform key `H` independent of
an exchangeable input pair `(X, X')`: for a joint probability law `μ` on `R × S × S` with first
marginal the uniform law on `R`, exchangeable second marginal, and product structure of the
marginals, the event `Φ H X = Φ H X'` has mass at most the mass of `X = X'` plus `ε`.

The hypothesis `hAU` is the book's ε-almost universality, `#(collisionFiber Φ s s') ≤ ε * |R|`
for distinct inputs `s ≠ s'`, i.e. the per-key collision probability is at most `ε`. -/
theorem collisionProbability_le_add (Φ : R → S → T) (ε : ℚ) (μ : Measure (R × S × S))
    [IsProbabilityMeasure μ] (hFirst : μ.fst = uniformOn (Set.univ : Set R))
    (hSwap : μ.snd = μ.snd.map Prod.swap) (hIndep : μ = μ.fst.prod μ.snd)
    (hAU : ∀ s s' : S, s ≠ s' →
      ((collisionFiber Φ s s').card : ℚ) ≤ ε * (Fintype.card R : ℚ)) :
    μ.real {p | Φ p.1 p.2.1 = Φ p.1 p.2.2} ≤
      μ.real {p | p.2.1 = p.2.2} + (ε : ℝ) :=
  sorry

end HashFamily

end
