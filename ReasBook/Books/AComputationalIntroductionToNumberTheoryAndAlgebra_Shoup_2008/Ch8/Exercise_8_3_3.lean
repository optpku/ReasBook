/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Definition_8_3_2_Distribution
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Definition_8_3_6

/-!
# Exercise 8.3.3: sums of uniform random variables along a surjective homomorphism

This file records Exercise 8.3.3 (numbered Exercise 8.14 in the source). Let
`ρ : G →+ G'` be a surjective homomorphism of finite abelian groups. If
`X : Ω → ρ ⁻¹' {g'}` and `Y : Ω → ρ ⁻¹' {h'}` are independent random variables under
`p : PMF Ω`, with `X` uniformly distributed over the fiber subtype `ρ ⁻¹' {g'}` and `Y`
uniformly distributed over the fiber subtype `ρ ⁻¹' {h'}`, then `X + Y` is uniformly
distributed over the fiber subtype `ρ ⁻¹' {g' + h'}`. Uniform distribution on a fiber is the
project owner `IsUniformlyDistributed` applied to the fiber subtype, and independence is
mathlib's `IndepFun` between the underlying `G`-valued variables.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace ProbabilityTheory

@[expose] public section

universe u

variable {Ω G G' : Type u}
  [MeasurableSpace Ω] [MeasurableSpace G] [MeasurableSpace G']
  [MeasurableSingletonClass Ω] [MeasurableSingletonClass G] [MeasurableSingletonClass G']
  [Fintype G] [Fintype G'] [AddCommGroup G] [AddCommGroup G']

/-- Fibers of a homomorphism from a finite group are finite. This provides the `Fintype`
instance needed to speak of the uniform distribution on a fiber subtype. -/
noncomputable instance instFintypeFiberOfHom (ρ : G →+ G') (b : G') :
    Fintype (ρ ⁻¹' ({b} : Set G')) :=
  (Set.toFinite (ρ ⁻¹' {b})).fintype

/-- The element `((X ω : G) + (Y ω : G))` lies in the fiber `ρ ⁻¹' {g' + h'}` whenever
`X ω` lies in the fiber `ρ ⁻¹' {g'}` and `Y ω` lies in the fiber `ρ ⁻¹' {h'}`. -/
theorem add_mem_fiber_of_mem_fiber (ρ : G →+ G') (g' h' : G') (x y : G)
    (hx : x ∈ ρ ⁻¹' ({g'} : Set G')) (hy : y ∈ ρ ⁻¹' ({h'} : Set G')) :
    x + y ∈ ρ ⁻¹' ({g' + h'} : Set G') := by
  show ρ (x + y) = g' + h'
  rw [ρ.map_add, hx, hy]

/-- The sum `X + Y` of fiber-valued random variables, as a random variable taking values in the
fiber subtype `ρ ⁻¹' {g' + h'}`. Its underlying `G`-valued variable is
`fun ω ↦ (X ω : G) + (Y ω : G)`. -/
noncomputable def fiberSumOfHom (ρ : G →+ G') (g' h' : G')
    (X : Ω → ρ ⁻¹' ({g'} : Set G')) (Y : Ω → ρ ⁻¹' ({h'} : Set G')) :
    Ω → ρ ⁻¹' ({g' + h'} : Set G') :=
  fun ω ↦ ⟨(X ω : G) + (Y ω : G),
    add_mem_fiber_of_mem_fiber ρ g' h' (X ω) (Y ω) (X ω).2 (Y ω).2⟩

/-- The underlying `G`-valued variable of `fiberSumOfHom` is pointwise addition. -/
theorem fiberSumOfHom_apply (ρ : G →+ G') (g' h' : G')
    (X : Ω → ρ ⁻¹' ({g'} : Set G')) (Y : Ω → ρ ⁻¹' ({h'} : Set G')) (ω : Ω) :
    (fiberSumOfHom ρ g' h' X Y ω : G) = (X ω : G) + (Y ω : G) := rfl

/-- Exercise 8.3.3: let `ρ : G →+ G'` be a surjective homomorphism of finite abelian groups.
If `X : Ω → ρ ⁻¹' {g'}` and `Y : Ω → ρ ⁻¹' {h'}` are independent random variables under
`p : PMF Ω`, with underlying variables `fun ω ↦ (X ω : G)` and `fun ω ↦ (Y ω : G)`, `X` is
uniformly distributed over the fiber subtype `ρ ⁻¹' {g'}`, and `Y` is uniformly distributed
over the fiber subtype `ρ ⁻¹' {h'}`, then `X + Y` is uniformly distributed over the fiber
subtype `ρ ⁻¹' {g' + h'}`, where the sum is `fiberSumOfHom ρ g' h' X Y`. The instances for the
two input fibers state that they are nonempty, as the uniform distributions on those fiber
subtypes require; the fiber of `g' + h'` is nonempty because it contains the sum of any element
of the two fibers by `add_mem_fiber_of_mem_fiber`. -/
theorem rvDist_add_of_surjective_fiber_uniform (p : PMF Ω) (ρ : G →+ G')
    (hρ : Function.Surjective ρ) (g' h' : G') (X : Ω → ρ ⁻¹' ({g'} : Set G'))
    (Y : Ω → ρ ⁻¹' ({h'} : Set G'))
    [Nonempty (ρ ⁻¹' ({g'} : Set G'))] [Nonempty (ρ ⁻¹' ({h'} : Set G'))]
    [Nonempty (ρ ⁻¹' ({g' + h'} : Set G'))]
    (hXY : IndepFun (fun ω ↦ (X ω : G)) (fun ω ↦ (Y ω : G)) p.toMeasure)
    (hX : IsUniformlyDistributed X p) :
    IsUniformlyDistributed (fiberSumOfHom ρ g' h' X Y) p := sorry

/-- Exercise 8.3.3 (1): point-mass form of the conclusion. Under the hypotheses of
`rvDist_add_of_surjective_fiber_uniform`, for every `z : G` in the fiber `ρ ⁻¹' {g' + h'}`,
the probability that `X + Y` equals `z` is the reciprocal cardinality of that fiber. -/
theorem rvDist_add_apply_of_surjective_fiber_uniform (p : PMF Ω) (ρ : G →+ G')
    (hρ : Function.Surjective ρ) (g' h' : G') (X : Ω → ρ ⁻¹' ({g'} : Set G'))
    (Y : Ω → ρ ⁻¹' ({h'} : Set G'))
    [Nonempty (ρ ⁻¹' ({g'} : Set G'))] [Nonempty (ρ ⁻¹' ({h'} : Set G'))]
    [Nonempty (ρ ⁻¹' ({g' + h'} : Set G'))]
    (hXY : IndepFun (fun ω ↦ (X ω : G)) (fun ω ↦ (Y ω : G)) p.toMeasure)
    (hX : IsUniformlyDistributed X p)
    {z : G} (hz : z ∈ ρ ⁻¹' ({g' + h'} : Set G')) :
    rvDist (fun ω ↦ (fiberSumOfHom ρ g' h' X Y ω : G)) p z =
      (Fintype.card (ρ ⁻¹' ({g' + h'} : Set G')) : ℝ≥0∞)⁻¹ := sorry

end

end ProbabilityTheory
