/-
Authors: Yankun Wang
-/

module

public import Mathlib.Probability.UniformOn
public import Mathlib.Probability.HasLaw
public import Mathlib.MeasureTheory.Measure.Map
public import Mathlib.Data.Set.Card
public import Mathlib.Data.Fintype.Card

/-!
# Regular functions and the uniform pushforward

The reusable primitives behind Proposition 8.3.1 of *A Computational Introduction to Number
Theory and Algebra* (the criterion printed there as Theorem 8.4). For finite sets `S` and `T`,
a function `f : S → T` is *regular* when every element of the image of `f` has the same number of
pre-images under `f`. The owner `Function.Regular` is a plain `Prop`-valued predicate on a raw
function, sitting beside `Function.Surjective` and `Function.Injective`.

The core consequence is the sample-space-free pushforward statement
`map_uniformOn_eq_uniformOn_of_surjective_regular`: pushing the uniform law on a finite set along
a surjective regular map yields the uniform law on the codomain. Downstream items (the
surjective-group-homomorphism corollary and the `ZMod`-sum examples of §8.3) import this module
directly instead of the full source-facing file.
-/

open MeasureTheory ProbabilityTheory

universe u v

@[expose] public section

set_option linter.unusedFintypeInType false
set_option linter.unusedDecidableInType false

namespace Function

/-- A function `f : S → T` is **regular** when every element of the image `Set.range f` has the
same number of pre-images under `f`. This is the source's notion for finite sets `S` and `T`: the
fiber cardinality `(f ⁻¹' {t}).ncard` is constant over `t ∈ Set.range f`.

It is a plain `Prop` on a raw function, not a bundled object and not a typeclass, since regularity
is a proved property of a specific map rather than an ambient inferable interface. -/
def Regular {S : Type u} {T : Type v} (f : S → T) : Prop :=
  ∀ t ∈ Set.range f, ∀ t' ∈ Set.range f, (f ⁻¹' {t}).ncard = (f ⁻¹' {t'}).ncard

/-- Normal form of regularity for a surjective function: when `f` is surjective its image is all of
`T`, so `Function.Regular f` is equivalent to the global statement that all fibers of `f` have
equal cardinality. This is the form consumed by the uniform pushforward theorem. -/
theorem regular_iff_of_surjective {S : Type u} {T : Type v} {f : S → T}
    (hf : Function.Surjective f) :
    Regular f ↔ ∀ t t' : T, (f ⁻¹' {t}).ncard = (f ⁻¹' {t'}).ncard := by
      constructor
      · intro h x y
        exact h x (hf x) y (hf y)
      · intro h x hx y hy
        exact h x y

end Function

namespace ProbabilityTheory

/-- **Core uniform pushforward.** If `S` and `T` are finite nonempty types and `f : S → T` is a
surjective, regular, measurable function, then pushing the uniform law `uniformOn Set.univ` on `S`
forward along `f` yields the uniform law `uniformOn Set.univ` on `T`.

This sample-space-free `Measure.map` statement is the reusable content of Proposition 8.3.1; the
`HasLaw` form for a random variable `X` follows from it by composing with `HasLaw.map_eq`. -/
theorem map_uniformOn_eq_uniformOn_of_surjective_regular {S : Type u} {T : Type v}
    [MeasurableSpace S] [MeasurableSpace T] [Fintype S] [Fintype T] [Nonempty S] [Nonempty T]
    {f : S → T}
    (hf : Function.Surjective f) (hreg : Function.Regular f) (hfm : Measurable f) :
    Measure.map f (uniformOn (Set.univ : Set S)) = uniformOn (Set.univ : Set T) := by
      classical
      let t : T := Classical.choice inferInstance
      let c := (f ⁻¹' {t}).ncard
      have hcard (A : Finset T) : (Finset.univ.filter (fun x : S => f x ∈ A)).card = A.card * c := by
        rw [← Finset.sum_card_fiberwise_eq_card_filter]
        apply Finset.sum_const_nat
        intro j hj
        have he : (↑(Finset.univ.filter (fun x : S => f x = j)) : Set S) = f ⁻¹' {j} := by
          ext x
          simp
        rw [← Set.ncard_coe_finset, he]
        exact hreg j (hf j) t (hf t)
      have htotal : Fintype.card S = Fintype.card T * c := by
        simpa using hcard (Finset.univ : Finset T)
      have hc : (c : ENNReal) ≠ 0 := by
        intro he
        have hz : c = 0 := by exact_mod_cast he
        rw [hz, mul_zero] at htotal
        exact Fintype.card_ne_zero htotal
      ext A hA
      rw [Measure.map_apply hfm hA, uniformOn_univ, uniformOn_univ,
        Measure.count_apply_finite' (Set.toFinite (f ⁻¹' A)) (hfm hA),
        Measure.count_apply_finite' (Set.toFinite A) hA]
      have he : (Set.toFinite (f ⁻¹' A)).toFinset =
          Finset.univ.filter (fun x : S => f x ∈ (Set.toFinite A).toFinset) := by
        ext x
        simp
      rw [he, hcard, htotal]
      push_cast
      exact ENNReal.mul_div_mul_right _ _ hc (ENNReal.natCast_ne_top c)

end ProbabilityTheory

end

-- Canonical reuse: the ambient notions named by this proposition.
#check @ProbabilityTheory.uniformOn
#check @ProbabilityTheory.uniformOn_apply_finset
#check @ProbabilityTheory.instIsProbabilityMeasure_uniformOn_univ
#check @ProbabilityTheory.HasLaw
#check @ProbabilityTheory.HasLaw.measure_eq
#check @MeasureTheory.Measure.map
#check @Set.ncard
