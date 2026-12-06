/-
Authors: Yankun Wang
-/

module

public import Mathlib.Probability.UniformOn
public import Mathlib.Probability.HasLaw
public import Mathlib.MeasureTheory.Measure.Prod

/-!
# Joint laws of pairs and the diagonal shift on `ZMod 2`

The reusable primitives behind Exercise 8.3.7 of the book. The source's "distribution of `(X, Y)`"
is the *joint (pair) law* of two random variables, owned here by the concrete measure
`jointLaw μ X Y := μ.map (fun ω ↦ (X ω, Y ω))` on `S × T`. The source's shifted pair
`(X + 1, Y + 1)` over `ZMod 2` is owned by the concrete map `shiftZMod2 p := (p.1 + 1, p.2 + 1)` on
`ZMod 2 × ZMod 2`, and the uniform law "uniformly distributed over `Z_2`" is the plain measure
`uniformZMod2 := uniformOn Set.univ` on `ZMod 2`.

All of these are explicit data (no `Classical.choice`, no `Nonempty`, no subtype packages):
`jointLaw` is `Measure.map` of the pairing map, `shiftZMod2` is addition of `1` in `ZMod 2`, and
`uniformZMod2` is `uniformOn`. Only normalization/measurability side conditions are deferred. This
module is imported directly by `Ch8/Exercise_8_3_7.lean` and may be reused by later Chapter 8
joint-law, pair-independence and translation-invariance items.
-/

open MeasureTheory ProbabilityTheory

@[expose] public section

namespace ProbabilityTheory

universe u v w v' w'

variable {Ω : Type u} {S : Type v} {T : Type w}

/-- The joint law (pair law) of two random variables `X : Ω → S` and `Y : Ω → T` under a
measure `μ` on `Ω`: the pushforward `μ.map (fun ω ↦ (X ω, Y ω))` of `μ` along the pairing
map. This is the concrete data owner of the source's "distribution of `(X, Y)`"; it is the pair law
of an arbitrary (sample-space) measure and does *not* presuppose independence of `X` and `Y`. -/
noncomputable def jointLaw [MeasurableSpace Ω] [MeasurableSpace S] [MeasurableSpace T]
    (μ : Measure Ω) (X : Ω → S) (Y : Ω → T) : Measure (S × T) :=
  μ.map fun ω ↦ (X ω, Y ω)

/-- Defining equation of `jointLaw`: the joint law of `(X, Y)` under `μ` is the pushforward of `μ`
along the pairing map `ω ↦ (X ω, Y ω)`. -/
theorem jointLaw_def [MeasurableSpace Ω] [MeasurableSpace S] [MeasurableSpace T]
    (μ : Measure Ω) (X : Ω → S) (Y : Ω → T) :
    jointLaw μ X Y = μ.map (fun ω ↦ (X ω, Y ω)) := sorry

/-- Functoriality of `jointLaw` under post-composition: pushing the joint law of `(X, Y)` along a
pair of maps `f : S → S'` and `g : T → T'` gives the joint law of `(f ∘ X, g ∘ Y)`. This
packages `Measure.map_map` for the pair law so downstream users can transport any further function
of the pair without unfolding the definition. -/
theorem map_jointLaw [MeasurableSpace Ω] [MeasurableSpace S] [MeasurableSpace T]
    {S' : Type v'} {T' : Type w'} [MeasurableSpace S'] [MeasurableSpace T'] (μ : Measure Ω)
    (X : Ω → S) (Y : Ω → T) (f : S → S') (g : T → T') (hf : Measurable f)
    (hg : Measurable g) :
    (jointLaw μ X Y).map (fun p ↦ (f p.1, g p.2)) = jointLaw μ (fun ω ↦ f (X ω))
      (fun ω ↦ g (Y ω)) := sorry

/-- The diagonal shift on `ZMod 2 × ZMod 2`: the map `p ↦ (p.1 + 1, p.2 + 1)` sending a pair to
`(x + 1, y + 1)`. This is the concrete data owner of the source's shifted pair `(X + 1, Y + 1)`
over `Z_2`. -/
def shiftZMod2 : ZMod 2 × ZMod 2 → ZMod 2 × ZMod 2 :=
  fun p ↦ (p.1 + 1, p.2 + 1)

/-- Value reading of `shiftZMod2`: it acts coordinatewise by adding `1` in `ZMod 2`. -/
theorem shiftZMod2_apply (p : ZMod 2 × ZMod 2) : shiftZMod2 p = (p.1 + 1, p.2 + 1) := sorry

/-- The diagonal shift `shiftZMod2` is a bijection of the four-point space `ZMod 2 × ZMod 2`; its
inverse is the diagonal shift by `-1`. This is a reusable support fact recording that
`(x, y) ↦ (x + 1, y + 1)` merely permutes the points of the pair space. -/
theorem shiftZMod2_bijective : Function.Bijective shiftZMod2 := sorry

/-- The uniform law on `Z_2`, realized as `uniformZMod2 := uniformOn Set.univ`. This is the law of
a random variable "uniformly distributed over `Z_2`" in the sense of the source. -/
noncomputable def uniformZMod2 : Measure (ZMod 2) :=
  uniformOn (Set.univ : Set (ZMod 2))

/-- Defining equation of `uniformZMod2`: it is the uniform measure `uniformOn Set.univ` on `Z_2`. -/
theorem uniformZMod2_def : uniformZMod2 = uniformOn (Set.univ : Set (ZMod 2)) := sorry

/-- The uniform law on `Z_2` is a probability measure. -/
instance isProbabilityMeasure_uniformZMod2 : IsProbabilityMeasure (uniformZMod2) :=
  instIsProbabilityMeasure_uniformOn_univ

/-- Translation invariance of the uniform law on `Z_2` under `x ↦ x + 1`: pushing `uniformZMod2`
along the shift by `1` leaves it unchanged. This is the one-variable primitive underlying the
shift-invariance of the joint law. -/
theorem map_uniformZMod2_add_one :
    (uniformZMod2).map (fun x : ZMod 2 ↦ x + 1) = uniformZMod2 := sorry

/-- Point-mass reading of the uniform law on `Z_2`: each of the two outcomes of `ZMod 2` carries
mass `1 / 2`. -/
theorem uniformZMod2_apply_singleton (a : ZMod 2) :
    uniformZMod2 ({a} : Set (ZMod 2)) = 1 / 2 := sorry

end ProbabilityTheory
