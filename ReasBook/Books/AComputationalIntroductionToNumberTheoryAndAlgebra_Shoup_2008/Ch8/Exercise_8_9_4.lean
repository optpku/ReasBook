/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Exercise_8_9_4_ConditionalCollision
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Exercise_8_9_4_TripleLaw
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Definition_8_8_1_StatisticalDistance
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.Combinatorics.HashFamily
public import Mathlib.Probability.Distributions.Uniform
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

/-!
# Conditional collision bound for the leftover hash lemma

The book's Exercise 8.71 (Exercise 8.9.4) bounds the statistical distance between the two triples
`(H, Φ_H(X), Z)` and `(H, Y, Z)`, where `{Φ_r}_{r ∈ R}` is a `(1 + α)/m`-almost universal family of
hash functions `S → T` with `m = |T|`, `H` is uniform over `R`, `Y` is uniform over `T`, and
`H`, `Y`, `(X, Z)` are mutually independent. With `U` the set of values of `Z` of non-zero
probability, `β(u)`
the conditional collision `∑ s, P[X = s | Z = u] ^ 2`, and `β' = ∑_{u ∈ U} β(u) P[Z = u]`:

* clause (a): `Δ[H, Φ_H(X), Z; H, Y, Z] ≤ 2⁻¹ √(m β' + α)`;
* clause (b): if `X` is uniform on a subset `S' ⊆ S` and `Z = f(X)`, then
  `Δ[H, Φ_H(X), Z; H, Y, Z] ≤ 2⁻¹ √(m |U| / |S'| + α)` with `U = f(S')`.

The formalization reduces the random-variable quantities to the two PMF-level laws `hashTripleLaw`
and `uniformTripleLaw` (from `Ch8.Exercise_8_9_4_TripleLaw`) and to the conditional-collision owners
`condSelfCollision`/`condCollisionMean` (from `Ch8.Exercise_8_9_4_ConditionalCollision`), using the
almost-universal hypothesis `HashFamily.IsAlmostUniversal`. The nonnegative collision parameter
is explicit as `-1 ≤ α`. With a singleton source, the pairwise condition alone is vacuous even at
negative collision parameters. The declarations below state clause (a)
for an arbitrary joint law `q : PMF (S × V)` of `(X, Z)`, clause (b) for the graph law of a function
`f : S → V` on a finite set `S'`, and a sample-space bridge recovering the source's random-variable
phrasing via `HasLaw` and `iIndepFun`.
-/

open MeasureTheory ProbabilityTheory ENNReal

public section

universe uR uS uT uV uΩ

namespace ProbabilityTheory

namespace PMF

variable {R : Type uR} {S : Type uS} {T : Type uT} {V : Type uV}

/-- Exercise 8.9.4 (a): for a `(1 + α)/m`-almost universal hash family `Φ : R → S → T` with
`m = |T|`, a joint law `q : PMF (S × V)` of `(X, Z)`, and a uniform key `H`, the statistical
distance between the triples `(H, Φ_H(X), Z)` and `(H, Y, Z)` (with `Y` uniform on `T`) satisfies
`Δ[H, Φ_H(X), Z; H, Y, Z] ≤ 2⁻¹ √(m β' + α)`, where `β' = condCollisionMean q` is the mean
conditional collision `∑_{u ∈ U} β(u) P[Z = u]`. -/
theorem delta_hashTriple_le [Fintype R] [Fintype S] [Fintype T] [Fintype V] [DecidableEq T]
    [DecidableEq V] [Nonempty R] [Nonempty T] (Φ : R → S → T) (q : PMF (S × V)) (α : ℚ)
    (_hα : -1 ≤ α) (hΦ : HashFamily.IsAlmostUniversal Φ ((1 + α) / (Fintype.card T : ℚ))) :
    (hashTripleLaw Φ q).statisticalDistance (uniformTripleLaw q) ≤
      2⁻¹ * Real.sqrt ((Fintype.card T : ℝ) * condCollisionMean q + (α : ℝ)) :=
  sorry

/-- Exercise 8.71(b). For a uniform draw from `S'` and `Z = f(X)`, the joint graph law
has mean conditional collision `|f(S')| / |S'|` by `condCollisionMean_uniform_graph`. -/
theorem delta_hashTriple_uniform_le [Fintype R] [Fintype S] [Fintype T] [Fintype V]
    [DecidableEq T] [DecidableEq V] [Nonempty R] [Nonempty T] (Φ : R → S → T) (S' : Finset S)
    (hS' : S'.Nonempty) (f : S → V) (α : ℚ)
    (hα : -1 ≤ α) (hΦ : HashFamily.IsAlmostUniversal Φ ((1 + α) / (Fintype.card T : ℚ))) :
    (hashTripleLaw Φ ((PMF.uniformOfFinset S' hS').map (fun s ↦ (s, f s)))).statisticalDistance
        (uniformTripleLaw ((PMF.uniformOfFinset S' hS').map (fun s ↦ (s, f s)))) ≤
      2⁻¹ * Real.sqrt ((Fintype.card T : ℝ) * implicitCollisionMean S' f + (α : ℝ)) := by
  rw [← condCollisionMean_uniform_graph S' hS' f]
  exact delta_hashTriple_le Φ _ α hα hΦ

/-- Exercise 8.71(b), with the collision mean written in terms of the two cardinalities. -/
theorem delta_hashTriple_uniform_le' [Fintype R] [Fintype S] [Fintype T] [Fintype V]
    [DecidableEq T] [DecidableEq V] [Nonempty R] [Nonempty T] (Φ : R → S → T) (S' : Finset S)
    (hS' : S'.Nonempty) (f : S → V) (α : ℚ)
    (hα : -1 ≤ α) (hΦ : HashFamily.IsAlmostUniversal Φ ((1 + α) / (Fintype.card T : ℚ))) :
    (hashTripleLaw Φ ((PMF.uniformOfFinset S' hS').map (fun s ↦ (s, f s)))).statisticalDistance
        (uniformTripleLaw ((PMF.uniformOfFinset S' hS').map (fun s ↦ (s, f s)))) ≤
      2⁻¹ * Real.sqrt ((Fintype.card T : ℝ) * ((S'.image f).card : ℝ) / (S'.card : ℝ)
        + (α : ℝ)) := by
  simpa only [implicitCollisionMean_eq_card_image_div, mul_div_assoc] using
    delta_hashTriple_uniform_le Φ S' hS' f α hα hΦ

/-- The index-dependent codomain of the family `(H, Y, (X, Z))` of Exercise 8.9.4: index `0` carries
the key `R`, index `1` the uniform output `T`, and index `2` the pair `(X, Z)` as a single
`S × V`-valued variable. Each entry is lifted with `ULift` into `Type (max uR uS uT uV)` so that the
three branches of the conditional codomain share one universe. -/
@[expose] def tripleFamilyType (R : Type uR) (S : Type uS) (T : Type uT) (V : Type uV) :
    Fin 3 → Type (max uR uS uT uV) :=
  fun i ↦
    if i = 0 then ULift.{max uR uS uT uV} R
    else if i = 1 then ULift.{max uR uS uT uV} T
    else ULift.{max uR uS uT uV} (S × V)

/-- The `Fin 3`-indexed family `(H, Y, (X, Z))` whose mutual independence is the standing hypothesis
of Exercise 8.9.4; it is the honest dependent family of random variables, with the pair `(X, Z)`
carried as a single `S × V`-valued variable. -/
def tripleFamily {Ω : Type uΩ} (H : Ω → R) (Y : Ω → T) (X : Ω → S) (Z : Ω → V) :
    (i : Fin 3) → Ω → tripleFamilyType R S T V i :=
  fun i ↦
    match i with
    | 0 => fun ω ↦ ⟨H ω⟩
    | 1 => fun ω ↦ ⟨Y ω⟩
    | 2 => fun ω ↦ ⟨(X ω, Z ω)⟩

/-- Exercise 8.9.4 (a), sample-space form: for random variables `H, X, Y, Z` on a probability space
`(Ω, μ)` with `H` uniform over `R` (via `HasLaw H (uniformOfFintype R)`), `Y` uniform over `T`, and
the family `H, Y, (X, Z)` mutually independent, and for a `(1 + α)/m`-almost universal family `Φ`
with `m = |T|`, the statistical distance between the laws of `(H, Φ_H(X), Z)` and `(H, Y, Z)` is at
most `2⁻¹ √(m β' + α)`, where `β' = condCollisionMean` of the joint law of `(X, Z)`. -/
theorem delta_hashTriple_of_randomVariables {Ω : Type uΩ}
    [Fintype R] [Fintype S] [Fintype T] [Fintype V]
    [DecidableEq T] [DecidableEq V] [Nonempty R] [Nonempty T]
    [MeasurableSpace Ω] [MeasurableSpace R] [MeasurableSpace S] [MeasurableSpace T]
    [MeasurableSpace V] [MeasurableSingletonClass R] [MeasurableSingletonClass S]
    [MeasurableSingletonClass T] [MeasurableSingletonClass V]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Φ : R → S → T) (H : Ω → R) (X : Ω → S) (Y : Ω → T) (Z : Ω → V) (α : ℚ)
    (hH : HasLaw H (PMF.uniformOfFintype R).toMeasure μ)
    (hY : HasLaw Y (PMF.uniformOfFintype T).toMeasure μ)
    (_hα : -1 ≤ α) (hΦ : HashFamily.IsAlmostUniversal Φ ((1 + α) / (Fintype.card T : ℚ)))
    (h1 : IsProbabilityMeasure (μ.map (fun ω ↦ (H ω, Φ (H ω) (X ω), Z ω))))
    (h2 : IsProbabilityMeasure (μ.map (fun ω ↦ (H ω, Y ω, Z ω))))
    (h3 : IsProbabilityMeasure (μ.map (fun ω ↦ (X ω, Z ω))))
    (hindep : iIndepFun
      (m := fun i ↦ match i with
        | 0 => (inferInstance : MeasurableSpace (ULift.{max uR uS uT uV} R))
        | 1 => (inferInstance : MeasurableSpace (ULift.{max uR uS uT uV} T))
        | 2 => (inferInstance : MeasurableSpace (ULift.{max uR uS uT uV} (S × V))))
      (tripleFamily H Y X Z) μ) :
    ((μ.map (fun ω ↦ (H ω, Φ (H ω) (X ω), Z ω))).toPMF).statisticalDistance
        ((μ.map (fun ω ↦ (H ω, Y ω, Z ω))).toPMF) ≤
      2⁻¹ * Real.sqrt ((Fintype.card T : ℝ) * condCollisionMean
        ((μ.map (fun ω ↦ (X ω, Z ω))).toPMF) + (α : ℝ)) :=
  sorry

end PMF

end ProbabilityTheory
