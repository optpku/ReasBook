/-
Authors: Yankun Wang
-/

module

public import Mathlib.Probability.UniformOn
public import Mathlib.Probability.HasLaw
public import Mathlib.MeasureTheory.Measure.Prod

/-!
# Resampling a variable according to membership in `T`

The concrete data behind Exercise 8.3.5. Given random variables `X` and `Y` with values in `S`
and a set `T : Set S`, the source defines `Z` to be `X` when `X ∈ T` and `Y` otherwise. Here `Z` is
the case-split function `resampleZ T X Y`, its law is studied through the pushforward of the pair
law `pairLaw μ X Y`, and the pair map is `pairResample T`. These owners are independent of the
uniformity and independence hypotheses and are reusable in later resampling and conditioning
exercises.
-/

open MeasureTheory ProbabilityTheory

@[expose] public section

namespace ProbabilityTheory

variable {Ω S : Type*}

/-- The resampled variable `Z` of Exercise 8.3.5: `resampleZ T X Y ω = X ω` if `X ω ∈ T` and
`resampleZ T X Y ω = Y ω` otherwise. -/
noncomputable def resampleZ (T : Set S) [DecidablePred (fun x : S => x ∈ T)] (X Y : Ω → S) :
    Ω → S := fun ω ↦ if X ω ∈ T then X ω else Y ω

/-- Defining equation of `resampleZ`: it is the case split `if X ω ∈ T then X ω else Y ω`. -/
theorem resampleZ_apply (T : Set S) [DecidablePred (fun x : S => x ∈ T)]
    (X Y : Ω → S) (ω : Ω) :
    resampleZ T X Y ω = if X ω ∈ T then X ω else Y ω := sorry

/-- The first branch of the source case split: if `X ω ∈ T`, then `Z ω = X ω`. -/
theorem resampleZ_eq_self (T : Set S) [DecidablePred (fun x : S => x ∈ T)] (X Y : Ω → S) (ω : Ω)
    (h : X ω ∈ T) :
    resampleZ T X Y ω = X ω := sorry

/-- The second branch of the source case split: if `X ω ∉ T`, then `Z ω = Y ω`. -/
theorem resampleZ_eq_other (T : Set S) [DecidablePred (fun x : S => x ∈ T)] (X Y : Ω → S) (ω : Ω)
    (h : X ω ∉ T) :
    resampleZ T X Y ω = Y ω := sorry

/-- Range compatibility: if both `X` and `Y` take values in `T`, then so does `Z`. -/
theorem resampleZ_mem_T (T : Set S) [DecidablePred (fun x : S => x ∈ T)] (X Y : Ω → S)
    (hX : ∀ ω, X ω ∈ T) (hY : ∀ ω, Y ω ∈ T) (ω : Ω) : resampleZ T X Y ω ∈ T := sorry

/-- The pair map underlying the resampling of Exercise 8.3.5: on a pair `(x, y)` it returns `x`
when `x ∈ T` and `y` otherwise, so that it realizes `Z` on the pair `(X, Y)`. -/
noncomputable def pairResample (T : Set S) [DecidablePred (fun x : S => x ∈ T)] : S × S → S :=
  fun p ↦ if p.1 ∈ T then p.1 else p.2

/-- Defining equation of `pairResample`: the case split on the first coordinate. -/
theorem pairResample_apply (T : Set S) [DecidablePred (fun x : S => x ∈ T)] (p : S × S) :
    pairResample T p = if p.1 ∈ T then p.1 else p.2 := sorry

/-- The joint law of the pair `(X, Y)` under `μ`, i.e. the pushforward of `μ` along the pair map
`ω ↦ (X ω, Y ω)`. -/
noncomputable def pairLaw [MeasurableSpace Ω] [MeasurableSpace S] (μ : Measure Ω) (X Y : Ω → S) :
    Measure (S × S) :=
  μ.map fun ω ↦ (X ω, Y ω)

/-- Specification of the pair law: for a measurable set `A` of pairs,
`pairLaw μ X Y A = μ {ω | (X ω, Y ω) ∈ A}`. -/
theorem pairLaw_apply [MeasurableSpace Ω] [MeasurableSpace S] (μ : Measure Ω) (X Y : Ω → S)
    {A : Set (S × S)} (hA : MeasurableSet A) :
    pairLaw μ X Y A = μ {ω | (X ω, Y ω) ∈ A} := sorry

/-- The pair law is a probability measure whenever `μ` is and the pair `(X, Y)` is measurable. -/
theorem isProbabilityMeasure_pairLaw [MeasurableSpace Ω] [MeasurableSpace S] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X Y : Ω → S} (hX : Measurable X) (hY : Measurable Y) :
    IsProbabilityMeasure (pairLaw μ X Y) := sorry

/-- Composition bridge: the resampled variable is the pair map applied to the pair, i.e.
`resampleZ T X Y = pairResample T ∘ fun ω ↦ (X ω, Y ω)`. -/
theorem resampleZ_eq_pairResample_comp (T : Set S) [DecidablePred (fun x : S => x ∈ T)]
    (X Y : Ω → S) :
    resampleZ T X Y = pairResample T ∘ fun ω ↦ (X ω, Y ω) := sorry

/-- The law of `Z` is the pushforward of the pair law along `pairResample T`. -/
theorem map_pairLaw_resampleZ [MeasurableSpace Ω] [MeasurableSpace S] (T : Set S)
    [DecidablePred (fun x : S => x ∈ T)] (μ : Measure Ω) (X Y : Ω → S) :
    (pairLaw μ X Y).map (pairResample T) = μ.map (resampleZ T X Y) := sorry

end ProbabilityTheory
