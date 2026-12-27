/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch19.Corollary_19_56
public import Mathlib.Topology.Instances.Discrete
public import Mathlib.Topology.Constructions
public import NumberFields_Keune_2023.Ch19.Lemma_19_78

/-! # Theorem 19.59 · Keune, *Number Fields* -/

@[expose] public section

universe u v

namespace NumberFieldText.Ch19

open Filter Set Topology

/- The pairwise directedness of Definition 19.16 allows an empty index. In
that case 19.59 fails, as shown below. Its proof uses a common upper bound for
a finite set of coordinates, including the empty set. -/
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

theorem dense_projectiveLimit_iff_full_coordinate_images {I : Type u}
    [Preorder I] [IsDirectedOrder I] [Nonempty I] (X : I → Type v)
    [∀ i, TopologicalSpace (X i)] [∀ i, DiscreteTopology (X i)] [∀ i, Finite (X i)]
    (f : ∀ ⦃i j : I⦄, i ≤ j → X j → X i) [InverseSystem f]
    (A : Set ↥(projectiveLimit X f)) :
    Dense A ↔ ∀ i, (fun x : ↥(projectiveLimit X f) => x.val i) '' A =
      Set.range (fun x : ↥(projectiveLimit X f) => x.val i) := by
  constructor
  · intro hd i
    apply Set.Subset.antisymm (Set.image_subset_range _ _)
    rintro b ⟨x, rfl⟩
    have hop : IsOpen {y : ↥(projectiveLimit X f) | y.1 i = x.1 i} :=
      (isOpen_discrete ({x.1 i} : Set (X i))).preimage
        ((continuous_apply i).comp continuous_subtype_val)
    obtain ⟨y, hy, ha⟩ := dense_iff_inter_open.mp hd _ hop ⟨x, rfl⟩
    exact ⟨y, ha, hy⟩
  · intro hall
    apply dense_iff_inter_open.mpr
    rintro U hu ⟨x, hx⟩
    have bounds (s : Finset I) :
        ∃ k, ∀ i ∈ s, ∀ a b : ↥(projectiveLimit X f), a.1 k = b.1 k → a.1 i = b.1 i := by
      obtain ⟨k, hk⟩ := finite_upper s
      exact ⟨k, fun i hi a b hab =>
        (a.2 (hk i hi)).symm.trans ((congrArg (f (hk i hi)) hab).trans (b.2 (hk i hi)))⟩
    obtain ⟨k, hk⟩ := exists_coordinate_fiber bounds hu x hx
    obtain ⟨y, hy, hcoord⟩ := (hall k).symm.subset (Set.mem_range_self x)
    exact ⟨y, hk hcoord, hy⟩

/-- For an empty index the empty subset of the limit satisfies all coordinate
equalities vacuously, yet it is not dense in the one-point limit. -/
theorem empty_index_density_counterexample {I : Type u} [Preorder I] [IsEmpty I]
    (X : I → Type v) [∀ i, TopologicalSpace (X i)]
    (f : ∀ ⦃i j : I⦄, i ≤ j → X j → X i) :
    (∀ i, (fun x : ↥(projectiveLimit X f) => x.1 i) '' ∅ =
      Set.range (fun x : ↥(projectiveLimit X f) => x.1 i)) ∧
      ¬ Dense (∅ : Set ↥(projectiveLimit X f)) := by
  refine ⟨fun i => isEmptyElim i, fun h => ?_⟩
  let a : ↥(projectiveLimit X f) := ⟨fun i => isEmptyElim i, by intro i; exact (IsEmpty.false i).elim⟩
  obtain ⟨_, _, ha⟩ := dense_iff_inter_open.mp h Set.univ isOpen_univ ⟨a, trivial⟩
  exact ha

end NumberFieldText.Ch19

open CategoryTheory
namespace Ch19

theorem dense_finiteGroupLimit_iff_full_coordinate_images {I : Type u}
    [Preorder I] [IsDirectedOrder I] [Nonempty I] (G : Iᵒᵖ ⥤ FiniteGrp.{u})
    (S : Set (finiteGroupLimit G)) :
    Dense S ↔ ∀ i, (finiteGroupLimitπ G i) '' S = Set.range (finiteGroupLimitπ G i) := by
  constructor
  · intro hd i
    apply Set.Subset.antisymm (Set.image_subset_range _ _)
    rintro _ ⟨x, rfl⟩
    obtain ⟨y, hy, hS⟩ := dense_iff_inter_open.mp hd _ (isOpen_kernelCoset G i x) ⟨x, rfl⟩
    exact ⟨y, hS, hy⟩
  · intro hs
    apply dense_iff_inter_open.mpr
    rintro U hU ⟨x, hx⟩
    obtain ⟨_, ⟨i, y, rfl⟩, hxy, hsub⟩ :=
      (isTopologicalBasis_kernelCosetFamily G).exists_subset_of_mem_open hx hU
    obtain ⟨z, hz, hzy⟩ := (hs i).symm.subset (Set.mem_range_self y)
    exact ⟨z, hsub hzy, hz⟩

end Ch19
