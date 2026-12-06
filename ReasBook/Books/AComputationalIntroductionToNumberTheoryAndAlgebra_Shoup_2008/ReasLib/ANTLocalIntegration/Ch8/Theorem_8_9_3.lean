/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Theorem_8_9_3_HashLaw
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Definition_8_8_1_StatisticalDistance
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Definition_8_9_1_Randomness
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Theorem_8_9_1
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.Combinatorics.HashFamily
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Remark_8_7_2
public import Mathlib.Probability.Distributions.Uniform
import all AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.Combinatorics.HashFamily
import all AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch8.Remark_8_7_2

/-!
# Theorem 8.9.3: the leftover hash lemma

The source statement (Theorem 8.37 in §8.9) concerns a `(1 + α)/m`-almost universal family of hash
functions `Φ : R → S → T`, `m = |T|`, and independent random variables `H` and `X`, with `H` uniform
over `R` and `X` taking values in `S`. If `β` is the collision probability of `X` and `δ'` is the
distance of `(H, Φ_H(X))` from uniform on `R × T`, then `δ' ≤ 2⁻¹ √(m β + α)`.

Everything depends only on the laws, so the statement is phrased for a source law `p : PMF S`:

* the pair `(H, Φ_H(X))` has law `PMF.leftoverHashLaw Φ p : PMF (R × T)` (the uniform key with the
  sample-then-hash map, so the source's independence of `H` and `X` is built into the law);
* `δ'` is `(leftoverHashLaw Φ p).statisticalDistance (PMF.uniformOfFintype (R × T))`;
* `β` is `PMF.collisionProbability p`;
* almost universality is `HashFamily.IsAlmostUniversal Φ ((1 + α) / m)`.

No hypothesis on `m β + α` is needed: `Real.sqrt` is `0` on a negative radicand, so the bound is
automatic there and no well-definedness side condition is imposed.

Companion API: `collisionProbability_leftoverHashLaw_le` exposes the source computation
`β' ≤ m⁻¹ (m β + α)` for the collision probability of the pair law, and
`isUniversal_leftoverHashLaw_distanceFromUniform_le` is the `α = 0` (universal family)
specialization.
-/

open MeasureTheory ProbabilityTheory ENNReal

public section

universe uR uS uT

namespace ProbabilityTheory

namespace PMF

variable {R : Type uR} {S : Type uS} {T : Type uT}

private theorem almostUniversal_real_bound [Fintype R] [Fintype T] [DecidableEq T]
    [Nonempty R] (Φ : R → S → T) (α : ℚ)
    (hΦ : HashFamily.IsAlmostUniversal Φ ((1 + α) / (Fintype.card T : ℚ))) :
    ∀ a b, a ≠ b →
      ((Finset.univ.filter (fun r => Φ r a = Φ r b)).card : ℝ) / Fintype.card R ≤
        (1 + (α : ℝ)) / Fintype.card T := by
  intro a b hab
  have hk : 0 < (Fintype.card R : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  apply (div_le_iff₀ hk).mpr
  have e := hΦ a b hab
  unfold HashFamily.collisionFiber at e
  exact_mod_cast e

/-- Theorem 8.9.3 (book Theorem 8.37, leftover hash lemma): let `Φ : R → S → T` be a
`(1 + α)/m`-almost universal family with `m = Fintype.card T`, let `H` be uniform over `R` and `X`
have law `p` on `S`, independent of `H`, with collision probability
`β = PMF.collisionProbability p`.
Then the distance `δ'` of the pair `(H, Φ_H(X))` from uniform on `R × T` satisfies
`δ' ≤ 2⁻¹ * Real.sqrt (m * β + α)`. No side condition on the radicand is imposed: this matches
the source, which likewise assumes nothing about `m β + α`. -/
theorem leftoverHashLaw_distanceFromUniform_le [Fintype R] [Fintype S] [Fintype T]
    [DecidableEq T] [Nonempty R] [Nonempty T] (Φ : R → S → T) (p : PMF S) (α : ℚ) (hα : 0 ≤ α)
    (hΦ : HashFamily.IsAlmostUniversal Φ ((1 + α) / (Fintype.card T : ℚ))) :
    (leftoverHashLaw Φ p).statisticalDistance (PMF.uniformOfFintype (R × T)) ≤
      2⁻¹ * Real.sqrt ((Fintype.card T : ℝ) * p.collisionProbability + (α : ℝ)) :=
  by
    rw [leftoverHashLaw_eq_independentHashLaw,
      AntStatements.Ch8.collisionProbability_eq_sourceCollisionProbability]
    exact AntStatements.Ch8.independentHashLaw_distance_bound Φ p (α : ℝ)
      (by exact_mod_cast hα) (almostUniversal_real_bound Φ α hΦ)

/-- The source's computation `β' ≤ m⁻¹ (m β + α)` for the collision probability `β'` of the pair
law `PMF.leftoverHashLaw Φ p`, with `m = Fintype.card T`. This is the collision-probability
companion of `leftoverHashLaw_distanceFromUniform_le`: it exposes the radicand `m β + α` as
`m β'` up to the factor `m⁻¹`, so downstream users can feed the pair law into Theorem 8.9.2
without unfolding `PMF.leftoverHashLaw`. -/
theorem collisionProbability_leftoverHashLaw_le [Fintype R] [Fintype S] [Fintype T]
    [DecidableEq T] [Nonempty R] [Nonempty T] (Φ : R → S → T) (p : PMF S) (α : ℚ) (hα : 0 ≤ α)
    (hΦ : HashFamily.IsAlmostUniversal Φ ((1 + α) / (Fintype.card T : ℚ))) :
    (leftoverHashLaw Φ p).collisionProbability ≤
      ((Fintype.card T : ℝ) * p.collisionProbability + 1 + (α : ℝ)) /
        ((Fintype.card R : ℝ) * Fintype.card T) :=
  by
    rw [leftoverHashLaw_eq_independentHashLaw,
      AntStatements.Ch8.collisionProbability_eq_sourceCollisionProbability,
      AntStatements.Ch8.collisionProbability_eq_sourceCollisionProbability]
    exact AntStatements.Ch8.independentHashLaw_collision_bound Φ p (α : ℝ)
      (by exact_mod_cast hα) (almostUniversal_real_bound Φ α hΦ)

/-- The `α = 0` (universal family) specialization of the leftover hash lemma: for a universal
family `Φ` and a source law `p`, the pair law `PMF.leftoverHashLaw Φ p` is within
`2⁻¹ * Real.sqrt (m * β)` in statistical distance of uniform on `R × T`. -/
theorem isUniversal_leftoverHashLaw_distanceFromUniform_le [Fintype R] [Fintype S] [Fintype T]
    [DecidableEq T] [Nonempty R] [Nonempty T] (Φ : R → S → T) (p : PMF S)
    (hΦ : HashFamily.IsUniversal Φ) :
    (leftoverHashLaw Φ p).statisticalDistance (PMF.uniformOfFintype (R × T)) ≤
      2⁻¹ * Real.sqrt ((Fintype.card T : ℝ) * p.collisionProbability) :=
  by
    have hh : HashFamily.IsAlmostUniversal Φ ((1 + (0 : ℚ)) / (Fintype.card T : ℚ)) := by
      simpa only [HashFamily.IsUniversal, add_zero] using hΦ
    simpa only [Rat.cast_zero, add_zero] using
      leftoverHashLaw_distanceFromUniform_le Φ p 0 le_rfl hh

end PMF

end ProbabilityTheory
