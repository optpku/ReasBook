/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Proposition_8_3_1
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Proposition_8_3_1_Regular
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Theorem_8_3_2_Regular
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Theorem_8_3_2_UniformPushforward
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Definition_8_3_2_Distribution
public import Mathlib.GroupTheory.Index

/-!
# Theorem 8.3.2: uniformity is preserved by surjective homomorphisms of finite abelian groups

Printed in the source as Theorem 8.5. If `rho : G →+ G'` is a surjective homomorphism of finite
abelian groups `G` and `G'`, and `X : Ω → G` is uniformly distributed over `G`, then `rho (X)` is
uniformly distributed over `G'`.

The source proof shows that `rho` is *regular*: every fiber is a coset of the kernel of `rho`, and
all cosets of a subgroup of a finite group have the same cardinality. Uniformity then pushes
forward by Theorem 8.4 (`Ch8/Proposition_8_3_1.lean`). The group-theoretic step is isolated as
`AddMonoidHom.regular_of_surjective`; the labeled statement lives at the repository's PMF
distribution layer (`rvDist`, `IsUniformlyDistributed`), with a `HasLaw` bridge companion.
-/

open MeasureTheory ProbabilityTheory

open scoped ENNReal

universe u v w

@[expose] public section

namespace ProbabilityTheory

/-- Theorem 8.3.2 (printed in the source as Theorem 8.5).

Suppose `rho : G →+ G'` is a surjective homomorphism of finite abelian groups `G` and `G'`, and
that the random variable `X : Ω → G` is uniformly distributed over `G`, i.e.
`rvDist X p = PMF.uniformOfFintype G`. Then `rho (X)` is uniformly distributed over `G'`:

`IsUniformlyDistributed (fun ω ↦ rho (X ω)) p`.

The sample space `Ω` is an arbitrary type with a mass function `p : PMF Ω`. Surjectivity of `rho`
and uniformity of `X` are explicit hypotheses; `rho` is regular by
`AddMonoidHom.regular_of_surjective`, and `rvDist` commutes with composition by `PMF.map_comp`. -/
theorem theorem_8_3_2_rvDist_uniformOfFintype_of_surjective {Ω : Type u} {G : Type v}
    {G' : Type w} [AddCommGroup G] [AddCommGroup G'] [Fintype G] [Fintype G'] [Nonempty G]
    [Nonempty G'] (p : PMF Ω) {rho : G →+ G'} (hsurj : Function.Surjective rho) {X : Ω → G}
    (hX : IsUniformlyDistributed X p) :
    IsUniformlyDistributed (fun ω ↦ rho (X ω)) p := by
      change rvDist X p = PMF.uniformOfFintype G at hX
      change rvDist (fun ω => rho (X ω)) p = PMF.uniformOfFintype G'
      rw [rvDist_comp_addMonoidHom, hX]
      exact PMF.uniformOfFintype_map_of_surjective_regular hsurj (AddMonoidHom.regular_of_surjective hsurj)

/-- Point-mass companion of the uniform pushforward statement: it recovers the source's
`P[rho (X) = g'] = 1 / |G'|` conclusion for every `g' : G'` under the same hypotheses. -/
theorem theorem_8_3_2_rvDist_apply_of_surjective_addMonoidHom {Ω : Type u} {G : Type v}
    {G' : Type w} [AddCommGroup G] [AddCommGroup G'] [Fintype G] [Fintype G'] [Nonempty G]
    [Nonempty G'] (p : PMF Ω) {rho : G →+ G'} (hsurj : Function.Surjective rho) {X : Ω → G}
    (hX : IsUniformlyDistributed X p) (g' : G') :
    rvDist (fun ω ↦ rho (X ω)) p g' = (Fintype.card G' : ℝ≥0∞)⁻¹ := by
      have h := theorem_8_3_2_rvDist_uniformOfFintype_of_surjective p hsurj hX
      change rvDist (fun ω => rho (X ω)) p = PMF.uniformOfFintype G' at h
      rw [h, PMF.uniformOfFintype_apply]

/-- `HasLaw` companion of the uniform pushforward statement: when `rho` is a surjective homomorphism
of finite abelian groups and `X` has law the uniform distribution on `G`, then `rho (X)` has law the
uniform distribution on `G'`. Measurability of `rho` and `X` are explicit since the measurable
structures are arbitrary. The `HasLaw`/`uniformOn` layer is finiteness-free, so only the
measurability of `rho` and `X` and the uniform law hypothesis are needed here; finiteness and
nonemptiness are stated in the PMF-layer main theorem, where `IsUniformlyDistributed` consumes
them. -/
theorem theorem_8_3_2_hasLaw_uniformOn_of_surjective_addMonoidHom {Ω : Type u} {G : Type v}
    {G' : Type w} [MeasurableSpace Ω] [MeasurableSpace G] [MeasurableSpace G']
    [AddCommGroup G] [AddCommGroup G'] [Fintype G] [Fintype G']
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {rho : G →+ G'} (hsurj : Function.Surjective rho) (hρm : Measurable ⇑rho) {X : Ω → G}
    (hXm : Measurable X) (hX : HasLaw X (uniformOn (Set.univ : Set G)) μ) :
    HasLaw (fun ω ↦ rho (X ω)) (uniformOn (Set.univ : Set G')) μ := by
      exact hasLaw_uniformOn_of_surjective_regular hsurj (AddMonoidHom.regular_of_surjective hsurj) hρm hX

end ProbabilityTheory

end

-- Canonical reuse: the ambient notions and core theorems behind this item.
#check @Function.Regular
#check @Function.regular_iff_of_surjective
#check @AddMonoidHom.card_fiber_eq_of_mem_range
#check @ProbabilityTheory.map_uniformOn_eq_uniformOn_of_surjective_regular
#check @ProbabilityTheory.rvDist
#check @ProbabilityTheory.IsUniformlyDistributed
#check @PMF.map_comp
#check @PMF.uniformOfFintype_apply
