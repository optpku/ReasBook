/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Remark_8_3_2_Independence
public import Mathlib.Probability.UniformOn
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.MeasureTheory.Measure.Real

/-!
# Exercise 8.6.9: pairwise independence does not force distinctness

The source (Exercise 8.42) exhibits, for every prime `p`, a pairwise independent family
`{X i}_{i ∈ ZMod p}` of random variables over `ZMod p` in which each `X i` is uniformly
distributed over `ZMod p`, and yet the probability that all the `X i` are distinct is only
`1 - 1/p`. This is the sharpness witness for the birthday-paradox bound of Theorem 8.28:
mutual independence is genuinely needed there, since pairwise independence alone cannot push
the collision probability below `1/2` when `n = m = p`.

The witness is the concrete affine family `X i (A, B) = A + B * i` over the sample space
`ZMod p × ZMod p` with the uniform distribution. Primality of `p` is used exactly so that
`ZMod p` is a field and `i - j` is invertible for `i ≠ j`, which makes two coordinates agree
precisely when the slope `B` vanishes; consequently `P[X i = X j] = 1/p` for every `i ≠ j`,
and the collision event has probability `1/p`. All three source properties (pairwise
independence, marginal uniformity, distinctness probability) are stated about this explicit
object, and the headline existence claim is recovered as a theorem.
-/

open MeasureTheory ProbabilityTheory

@[expose] public section

namespace ZModLinearFamily

/-- The affine random family of the exercise: on the sample space `ZMod p × ZMod p` with
coordinates `(A, B)`, the `i`-th random variable is `X i (A, B) = A + B * i`. This is the explicit
witness whose existence the exercise asserts; it is concrete data with no deferred content. -/
def family (p : ℕ) [Fact p.Prime] : ZMod p → ZMod p × ZMod p → ZMod p :=
  fun i ω ↦ ω.1 + ω.2 * i

/-- Value/spec lemma for `family`: the `i`-th coordinate evaluated at `(A, B)` is `A + B * i`. -/
theorem family_apply (p : ℕ) [Fact p.Prime] (i : ZMod p) (ω : ZMod p × ZMod p) :
    family p i ω = ω.1 + ω.2 * i := rfl

/-- The collision event `𝒞` of the exercise: the event that two distinct coordinates of the
family agree. This is a concrete event (`Set`), not a proof obligation. -/
def collision (p : ℕ) [Fact p.Prime] : Set (ZMod p × ZMod p) :=
  {ω | ∃ i j : ZMod p, i ≠ j ∧ family p i ω = family p j ω}

/-- The distinctness event: the event that the map `i ↦ family p i ω` is injective, i.e. all the
random variables `X i` take pairwise distinct values. This is a concrete event (`Set`). -/
def distinct (p : ℕ) [Fact p.Prime] : Set (ZMod p × ZMod p) :=
  {ω | Function.Injective (fun i : ZMod p ↦ family p i ω)}

/-- Membership spec for `collision`: `ω` lies in the collision event exactly when some two
distinct coordinates of the family agree at `ω`. -/
theorem mem_collision_iff (p : ℕ) [Fact p.Prime] (ω : ZMod p × ZMod p) :
    ω ∈ collision p ↔ ∃ i j : ZMod p, i ≠ j ∧ family p i ω = family p j ω := Iff.rfl

/-- The mathematical heart of the construction: primality of `p` makes `ZMod p` a field, so for
distinct indices `i ≠ j` the difference `i - j` is invertible and the two coordinates agree at `ω`
exactly when the slope `ω.2` vanishes. In particular collisions are independent of the position
`i, j` and occur precisely on the hyperplane `B = 0`. -/
theorem collision_iff_family_eq (p : ℕ) [Fact p.Prime] {i j : ZMod p} (hij : i ≠ j)
    (ω : ZMod p × ZMod p) :
    family p i ω = family p j ω ↔ ω.2 = 0 := sorry

/-- The family `{X i}_{i ∈ ZMod p}` is pairwise independent under the uniform distribution on
the sample space `ZMod p × ZMod p`, stated as `2`-wise independence in the sense of
`ProbabilityTheory.kWiseIndep`, the §8.3 owner for pairwise independence. -/
theorem pairwiseIndependent (p : ℕ) [Fact p.Prime] :
    kWiseIndep (family p) 2 (uniformOn (Set.univ : Set (ZMod p × ZMod p))) := sorry

/-- Each coordinate `X i` of the family is uniformly distributed over `ZMod p` under the uniform
distribution on the sample space, spelled as an equality of pushforward measures to match
`BallsAndBins.Setup.IsUniform`. -/
theorem isUniform (p : ℕ) [Fact p.Prime] (i : ZMod p) :
    Measure.map (family p i) (uniformOn (Set.univ : Set (ZMod p × ZMod p))) =
      uniformOn (Set.univ : Set (ZMod p)) := sorry

/-- Complementary form of the distinctness probability: since collisions occur exactly on the
hyperplane `B = 0` of measure `1/p`, the collision event itself has probability `1/p`. -/
theorem probability_collision (p : ℕ) [Fact p.Prime] :
    (uniformOn (Set.univ : Set (ZMod p × ZMod p))).real (collision p) = (p : ℝ)⁻¹ := sorry

/-- Distinctness probability for `ZModLinearFamily.family`: the probability that all the random
variables `X i` are distinct is `1 - 1/p`, the exact value claimed by the source. -/
theorem probability_distinct (p : ℕ) [Fact p.Prime] :
    (uniformOn (Set.univ : Set (ZMod p × ZMod p))).real (distinct p) = 1 - (p : ℝ)⁻¹ := sorry

/-- Exercise 8.6.9: for every prime `p` there exists a pairwise independent family of random
variables `{X i}_{i ∈ ZMod p}`, each uniformly distributed over `ZMod p`, whose probability of
being all distinct is `1 - 1/p`. The witness is the explicit affine family
`(A, B) ↦ A + B * i` on `ZMod p × ZMod p`. -/
theorem exists_pairwiseIndependent (p : ℕ) [Fact p.Prime] :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (X : ZMod p → Ω → ZMod p),
      kWiseIndep X 2 μ ∧
        (∀ i : ZMod p, Measure.map (X i) μ = uniformOn (Set.univ : Set (ZMod p))) ∧
        μ.real {ω | Function.Injective (fun i : ZMod p ↦ X i ω)} = 1 - (p : ℝ)⁻¹ := sorry

end ZModLinearFamily

end
