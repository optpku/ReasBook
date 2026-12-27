/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import Mathlib.Topology.Algebra.Category.ProfiniteGrp.Limits
public import Mathlib.Topology.Bases
public import Mathlib.Topology.Constructions
public import NumberFields_Keune_2023.Ch19.Notation_19_44_ProjectiveLimit

/-! # Lemma 19.58 · Keune, *Number Fields* -/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open scoped Pointwise

universe w

namespace Ch19

open Filter Set Topology Opposite

private theorem finite_upper {I : Type*} [Preorder I] [IsDirectedOrder I] [Nonempty I]
    (s : Finset I) : ∃ i, ∀ j ∈ s, j ≤ i := by
  classical
  induction s using Finset.induction with
  | empty => exact ⟨Classical.arbitrary I, by simp⟩
  | insert a s ha ih =>
    obtain ⟨i, hi⟩ := ih
    obtain ⟨k, hak, hik⟩ := exists_ge_ge a i
    exact ⟨k, fun j hj => (Finset.mem_insert.mp hj).elim
      (fun he => he ▸ hak) (fun h => (hi j h).trans hik)⟩

private theorem exists_coordinate_fiber {I : Type*} {X : I → Type*}
    [∀ i, TopologicalSpace (X i)] {S : Set (∀ i, X i)}
    (bounds : ∀ s : Finset I, ∃ k, ∀ i ∈ s, ∀ x y : S, x.1 k = y.1 k → x.1 i = y.1 i)
    {U : Set S} (hU : IsOpen U) (x : S) (hx : x ∈ U) :
    ∃ i, {y : S | y.1 i = x.1 i} ⊆ U := by
  obtain ⟨V, hV, rfl⟩ := isOpen_induced_iff.mp hU
  have hn : V ∈ 𝓝 x.1 := hV.mem_nhds hx
  rw [nhds_pi, Filter.mem_pi'] at hn
  obtain ⟨s, T, hT, hsub⟩ := hn
  obtain ⟨k, hk⟩ := bounds s
  refine ⟨k, fun y hy => hsub (fun i hi => ?_)⟩
  rw [hk i hi y x hy]
  exact mem_of_mem_nhds (hT i)

/-- The projective limit `G = lim_i G i` of a projective system of finite discrete groups, as a
profinite group: the explicit limit cone of the diagram `G ⋙ forget₂ FiniteGrp ProfiniteGrp`. -/
noncomputable abbrev finiteGroupLimit {I : Type w} [Preorder I] [IsDirectedOrder I]
    (G : Iᵒᵖ ⥤ FiniteGrp.{w}) : ProfiniteGrp.{w} :=
  (ProfiniteGrp.limitCone (G ⋙ forget₂ FiniteGrp.{w} ProfiniteGrp.{w})).pt

/-- The `i`-th projection `p i : G → G i` of the projective limit of a projective system of finite
discrete groups. -/
noncomputable def finiteGroupLimitπ {I : Type w} [Preorder I] [IsDirectedOrder I]
    (G : Iᵒᵖ ⥤ FiniteGrp.{w}) (i : Iᵒᵖ) :
    finiteGroupLimit G →* (G ⋙ forget₂ FiniteGrp.{w} ProfiniteGrp.{w}).obj i :=
  (ContinuousMonoidHom.toMonoidHom
    ((ProfiniteGrp.limitCone
      (G ⋙ forget₂ FiniteGrp.{w} ProfiniteGrp.{w})).π.app i).hom)

/-- The family of cosets of the kernels of the projections `p i : G → G i` of a projective limit of
finite discrete groups: the sets `p i ⁻¹' {p i x}` for `i : Iᵒᵖ` and `x : G`. These are exactly
the left cosets of `Ker (p i)`. -/
noncomputable def kernelCosetFamily {I : Type w} [Preorder I] [IsDirectedOrder I]
    (G : Iᵒᵖ ⥤ FiniteGrp.{w}) : Set (Set (finiteGroupLimit G)) :=
  {S | ∃ (i : Iᵒᵖ) (x : finiteGroupLimit G),
    S = {y | finiteGroupLimitπ G i y = finiteGroupLimitπ G i x}}

/-- A set belongs to the kernel coset family if and only if it is the coset `p i ⁻¹' {p i x}` of
the kernel of some projection `p i`. -/
theorem mem_kernelCosetFamily {I : Type w} [Preorder I] [IsDirectedOrder I]
    (G : Iᵒᵖ ⥤ FiniteGrp.{w}) (S : Set (finiteGroupLimit G)) :
    S ∈ kernelCosetFamily G ↔
      ∃ (i : Iᵒᵖ) (x : finiteGroupLimit G),
        S = {y | finiteGroupLimitπ G i y = finiteGroupLimitπ G i x} := Iff.rfl

theorem kernelCoset_eq_leftCoset {I : Type w} [Preorder I] [IsDirectedOrder I]
    (G : Iᵒᵖ ⥤ FiniteGrp.{w}) (i : Iᵒᵖ) (x : finiteGroupLimit G) :
    x • ((MonoidHom.ker (finiteGroupLimitπ G i) : Subgroup (finiteGroupLimit G)) :
        Set (finiteGroupLimit G)) =
      {y | finiteGroupLimitπ G i y = finiteGroupLimitπ G i x} := by
  ext y
  rw [mem_leftCoset_iff]
  change finiteGroupLimitπ G i (x⁻¹ * y) = 1 ↔ _
  rw [map_mul, map_inv, inv_mul_eq_one]
  exact eq_comm

/-- Cosets of the kernel of the projection `p i` are open, because the finite group `G i` is
discrete, so each of its points is open. -/
theorem isOpen_kernelCoset {I : Type w} [Preorder I] [IsDirectedOrder I]
    (G : Iᵒᵖ ⥤ FiniteGrp.{w}) (i : Iᵒᵖ) (x : finiteGroupLimit G) :
    IsOpen {y | finiteGroupLimitπ G i y = finiteGroupLimitπ G i x} := by
  let F := G ⋙ forget₂ FiniteGrp.{w} ProfiniteGrp.{w}
  letI : Finite (F.obj i) := inferInstanceAs (Finite (G.obj i))
  exact (isOpen_discrete ({finiteGroupLimitπ G i x} : Set (F.obj i))).preimage
    ((ProfiniteGrp.limitCone F).π.app i).hom.continuous

theorem isTopologicalBasis_kernelCosetFamily {I : Type w}
    [Preorder I] [IsDirectedOrder I] [Nonempty I] (G : Iᵒᵖ ⥤ FiniteGrp.{w}) :
    TopologicalSpace.IsTopologicalBasis (kernelCosetFamily G) := by
  classical
  let F := G ⋙ forget₂ FiniteGrp.{w} ProfiniteGrp.{w}
  let S : Set (∀ i, F.obj i) := (ProfiniteGrp.limitConePtAux F : Set (∀ i, F.obj i))
  apply TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds
  · rintro _ ⟨i, x, rfl⟩
    exact isOpen_kernelCoset G i x
  · intro x U hx hU
    have bounds (s : Finset Iᵒᵖ) :
        ∃ k, ∀ i ∈ s, ∀ a b : S, a.1 k = b.1 k → a.1 i = b.1 i := by
      obtain ⟨k, hk⟩ := finite_upper (s.image unop)
      refine ⟨op k, fun i hi a b hab => ?_⟩
      let f : op k ⟶ i := (homOfLE (hk i.unop (Finset.mem_image_of_mem _ hi))).op
      exact (a.2 f).symm.trans ((congrArg (fun t => F.map f t) hab).trans (b.2 f))
    obtain ⟨i, hi⟩ := exists_coordinate_fiber (S := S) bounds hU x hx
    exact ⟨_, ⟨i, x, rfl⟩, rfl, hi⟩

theorem not_basis_kernelCosetFamily_of_isEmpty {I : Type w}
    [Preorder I] [IsDirectedOrder I] [IsEmpty I] (G : Iᵒᵖ ⥤ FiniteGrp.{w}) :
    ¬ TopologicalSpace.IsTopologicalBasis (kernelCosetFamily G) := by
  intro hb
  obtain ⟨_, ⟨i, _, _⟩, _, _⟩ := hb.mem_nhds_iff.mp
    (Filter.univ_mem : Set.univ ∈ 𝓝 (1 : finiteGroupLimit G))
  exact isEmptyElim i.unop

end Ch19
