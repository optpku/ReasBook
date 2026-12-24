/-
Authors: Yifan Bai, Zichen Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@27b1884b425e21534fa998f6ea571f578671cc34:ReasBook/Books/ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017/README.md (Contributors).
-/

import Mathlib
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap01.Text_1_0_47

open Filter
open scoped Topology

universe u

variable {X : Type u} [TopologicalSpace X]

/-- The closed-set finite-intersection property relative to a subset `C` of a topological space. -/
def ClosedSetFiniteIntersectionPropertyIn (C : Set X) : Prop :=
  ∀ ⦃J : Type u⦄ (Z : J → Set X),
    (∀ j, IsClosed (Z j)) →
      (∀ I : Finset J, (C ∩ ⋂ i ∈ I, Z i).Nonempty) →
        (C ∩ ⋂ j, Z j).Nonempty

/-- Every net with values in `C` has a cluster point in `C`. -/
def EveryNetHasClusterPointIn (C : Set X) : Prop :=
  ∀ ⦃A : Type*⦄ [Nonempty A] [Preorder A] [IsDirectedOrder A] (u : A → X),
    (∀ a, u a ∈ C) → ∃ x ∈ C, MapClusterPt x atTop u

/-- Every net with values in `C` has a subnet converging to a point of `C`. -/
def EveryNetHasConvergentSubnetIn (C : Set X) : Prop :=
  ∀ ⦃A : Type*⦄ [Nonempty A] [Preorder A] [IsDirectedOrder A] (u : A → X),
    (∀ a, u a ∈ C) →
      ∃ x ∈ C, ∃ (B : Type*) (_ : Nonempty B) (_ : Preorder B) (_ : IsDirectedOrder B)
        (φ : B → A),
        Monotone φ ∧ Tendsto φ atTop atTop ∧ Tendsto (u ∘ φ) atTop (𝓝 x)

/-- A subset is compact iff every family of closed sets with the finite-intersection property
meets it. -/
theorem isCompact_iff_closedSetFiniteIntersectionPropertyIn (C : Set X) :
    IsCompact C ↔ ClosedSetFiniteIntersectionPropertyIn C := by
  constructor
  · intro hC J Z hZ hfinite
    by_contra hCZ
    rcases (isCompact_iff_finite_subfamily_closed.mp hC) Z hZ
        (Set.not_nonempty_iff_eq_empty.mp hCZ) with ⟨I, hI⟩
    exact (Set.not_nonempty_iff_eq_empty.mpr hI) (hfinite I)
  · intro hC
    refine (isCompact_iff_finite_subfamily_closed.mpr ?_)
    intro J Z hZ hCZ
    by_contra hfinite
    have hfinite' : ∀ I : Finset J, (C ∩ ⋂ i ∈ I, Z i).Nonempty := by
      intro I
      by_contra hI
      exact hfinite ⟨I, Set.not_nonempty_iff_eq_empty.mp hI⟩
    exact (Set.not_nonempty_iff_eq_empty.mpr hCZ) (hC Z hZ hfinite')

/- The equivalences below index nets and subnets in the universe of `X`. They fail for badly matched
universes: a net over all small ordinals has no subnet with a small index type, and small nets do
not detect that a large space is not compact. -/

/-- The cluster-point criterion and the convergent-subnet criterion are equivalent. -/
theorem everyNetHasClusterPointIn_iff_everyNetHasConvergentSubnetIn (C : Set X) :
    EveryNetHasClusterPointIn.{u, u} C ↔ EveryNetHasConvergentSubnetIn.{u, u, u} C := by
  constructor
  · intro h A _ _ _ ξ hξ
    obtain ⟨x, hxC, hx⟩ := h ξ hξ
    exact ⟨x, hxC, mapClusterPt_atTop_iff_exists_subnet_tendsto.1 hx⟩
  · intro h A _ _ _ ξ hξ
    obtain ⟨x, hxC, hx⟩ := h ξ hξ
    exact ⟨x, hxC, mapClusterPt_atTop_iff_exists_subnet_tendsto.2 hx⟩

/-- Every net in `C` has a cluster point in `C` iff `C` is compact. -/
-- Proof sketch: compactness gives cluster points for maps into a compact set by
-- `IsCompact.exists_mapClusterPt`; conversely, for closed sets `Z j` with the finite-intersection
-- property, choose points of `C ∩ ⋂ i ∈ I, Z i` along the net of finite index sets `I`.
theorem isCompact_iff_everyNetHasClusterPointIn [T2Space X] (C : Set X) :
    IsCompact C ↔ EveryNetHasClusterPointIn.{u, u} C := by
  constructor
  · intro hC A _ _ _ ξ hξ
    exact hC.exists_mapClusterPt (tendsto_principal.2 (Eventually.of_forall hξ))
  · intro h
    rw [isCompact_iff_closedSetFiniteIntersectionPropertyIn]
    intro J Z hZ hfinite
    choose ξ hξ using hfinite
    obtain ⟨x, hxC, hx⟩ := h ξ fun I ↦ (hξ I).1
    refine ⟨x, hxC, Set.mem_iInter.2 fun j ↦
      isClosed_iff_clusterPt.1 (hZ j) x (ClusterPt.mono hx ?_)⟩
    -- From `{j}` on, the net stays in `Z j`.
    refine le_principal_iff.2 (mem_map.2 ((eventually_ge_atTop {j}).mono fun I hI ↦ ?_))
    exact Set.mem_iInter₂.1 (hξ I).2 j (hI (Finset.mem_singleton_self j))

/-- Every net in `C` has a convergent subnet with limit in `C` iff `C` is compact. -/
theorem isCompact_iff_everyNetHasConvergentSubnetIn [T2Space X] (C : Set X) :
    IsCompact C ↔ EveryNetHasConvergentSubnetIn.{u, u, u} C :=
  (isCompact_iff_everyNetHasClusterPointIn C).trans
    (everyNetHasClusterPointIn_iff_everyNetHasConvergentSubnetIn C)

/-- Fact 1.11: for a subset `C` of a Hausdorff topological space, compactness, the closed-set
finite-intersection property relative to `C`, the existence of cluster points for all nets in `C`,
and the existence of convergent subnets for all nets in `C` are equivalent. -/
theorem isCompact_tfae [T2Space X] (C : Set X) :
    List.TFAE [
      IsCompact C,
      ClosedSetFiniteIntersectionPropertyIn C,
      EveryNetHasClusterPointIn.{u, u} C,
      EveryNetHasConvergentSubnetIn.{u, u, u} C
    ] := by
  tfae_have 1 ↔ 2 := isCompact_iff_closedSetFiniteIntersectionPropertyIn C
  tfae_have 1 ↔ 3 := isCompact_iff_everyNetHasClusterPointIn C
  tfae_have 3 ↔ 4 := everyNetHasClusterPointIn_iff_everyNetHasConvergentSubnetIn C
  tfae_finish
