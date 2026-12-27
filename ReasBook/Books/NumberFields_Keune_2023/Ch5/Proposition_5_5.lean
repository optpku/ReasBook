/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch5.Proposition_5_5_Lattice
public import Mathlib.Data.List.TFAE
public import Mathlib.Topology.MetricSpace.Bounded

/-! # Proposition 5.3 · Keune, *Number Fields* -/

@[expose] public section

universe u

theorem finite_inter_isBounded_of_discreteTopology {E : Type u} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (L : Submodule ℤ E) (h : DiscreteTopology L) :
    ∀ B : Set E, Bornology.IsBounded B → (B ∩ (L : Set E)).Finite := by
  intro B hB
  refine Metric.finite_isBounded_inter_isClosed DiscreteTopology.isDiscrete hB ?_
  change IsClosed (L.toAddSubgroup : Set E)
  exact AddSubgroup.isClosed_of_discrete

theorem isZLatticeInSubspace_of_finite_inter_isBounded {E : Type u} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (L : Submodule ℤ E)
    (h : ∀ B : Set E, Bornology.IsBounded B → (B ∩ (L : Set E)).Finite) :
    IsZLatticeInSubspace L := by
  classical
  let F := (Metric.ball (0 : E) 1 ∩ (L : Set E)) \ {0}
  have hF : F.Finite := (h _ Metric.isBounded_ball).sdiff
  haveI : DiscreteTopology L := by
    apply discreteTopology_iff_isOpen_singleton_zero.mpr
    refine ⟨Metric.ball 0 1 ∩ Fᶜ, Metric.isOpen_ball.inter hF.isClosed.isOpen_compl, ?_⟩
    ext x
    change ((x : E) ∈ Metric.ball 0 1 ∧ (x : E) ∉ F) ↔ x = 0
    constructor
    · intro ⟨hx, hnot⟩
      by_contra hn
      exact hnot ⟨⟨hx, x.property⟩, fun hz ↦ hn (Subtype.ext hz)⟩
    · rintro rfl
      exact ⟨Metric.mem_ball_self zero_lt_one, fun hz ↦ hz.2 rfl⟩
  let W := Submodule.span ℝ (L : Set E)
  let f := W.subtype
  let L₀ := L.comap (f.restrictScalars ℤ)
  have hm : L₀.map (f.restrictScalars ℤ) = L := by
    apply Submodule.map_comap_eq_self
    intro x hx
    exact ⟨⟨x, Submodule.subset_span hx⟩, rfl⟩
  have himg : f '' L₀ = L := SetLike.ext'_iff.mp hm
  haveI : DiscreteTopology L₀ :=
    DiscreteTopology.preimage_of_continuous_injective (L : Set E)
      (LinearMap.continuous_of_finiteDimensional f) (Submodule.injective_subtype _)
  haveI : IsZLattice ℝ L₀ := ⟨by
    rw [← (Submodule.map_injective_of_injective (Submodule.injective_subtype W)).eq_iff,
      Submodule.map_span, Submodule.map_top, Submodule.range_subtype, himg]⟩
  let b := Module.finBasis ℤ L₀
  let v := b.ofZLatticeBasis ℝ
  refine ⟨_, f ∘ v, v.linearIndependent.map' f (LinearMap.ker_eq_bot.mpr (Submodule.injective_subtype W)), ?_⟩
  apply hm.symm.trans
  apply (congrArg (Submodule.map (f.restrictScalars ℤ)) (b.ofZLatticeBasis_span ℝ).symm).trans
  rw [Submodule.map_span]
  exact congrArg (Submodule.span ℤ) (Set.range_comp f v).symm

theorem discreteTopology_of_isZLatticeInSubspace {E : Type u} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (L : Submodule ℤ E)
    (h : IsZLatticeInSubspace L) : DiscreteTopology L := by
  classical
  obtain ⟨m, v, hi, rfl⟩ := h
  let b := Module.Basis.extend hi.linearIndepOn_id
  have hsub : Submodule.span ℤ (Set.range v) ≤ Submodule.span ℤ (Set.range b) :=
    Submodule.span_mono (by
      rw [Module.Basis.range_extend]
      exact hi.linearIndepOn_id.subset_extend _)
  letI : Finite (hi.linearIndepOn_id.extend (Set.subset_univ _)) :=
    Module.Finite.finite_basis b
  apply DiscreteTopology.of_subset (s := (Submodule.span ℤ (Set.range b) : Set E)) _ hsub
  exact (inferInstance : DiscreteTopology (Submodule.span ℤ (Set.range b)))

theorem IsZLatticeInSubspace.tfae {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (L : Submodule ℤ E) :
    List.TFAE
      [DiscreteTopology L,
        (∀ B : Set E, Bornology.IsBounded B → (B ∩ (L : Set E)).Finite),
        IsZLatticeInSubspace L] := by
  tfae_have 1 → 2 := finite_inter_isBounded_of_discreteTopology L
  tfae_have 2 → 3 := isZLatticeInSubspace_of_finite_inter_isBounded L
  tfae_have 3 → 1 := discreteTopology_of_isZLatticeInSubspace L
  tfae_finish

theorem isZLatticeInSubspace_iff_discreteTopology {E : Type u} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (L : Submodule ℤ E) :
    IsZLatticeInSubspace L ↔ DiscreteTopology L := by
  exact ⟨discreteTopology_of_isZLatticeInSubspace L, fun h ↦
    isZLatticeInSubspace_of_finite_inter_isBounded L (finite_inter_isBounded_of_discreteTopology L h)⟩
