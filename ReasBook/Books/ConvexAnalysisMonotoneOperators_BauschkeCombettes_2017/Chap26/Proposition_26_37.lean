/-
Authors: Yifan Bai, Zichen Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@27b1884b425e21534fa998f6ea571f578671cc34:ReasBook/Books/ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017/README.md (Contributors).
-/

import Mathlib
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap06.Definition_6_38
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap09.Proposition_9_18
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap20.Definition_20_1
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap26.Text_26_0_1
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap26.Problem_26_28

open scoped InnerProductSpace Pointwise Set SetValuedOperator

universe u v

attribute [-instance] Prod.toNorm Prod.seminormedAddCommGroup Prod.normedAddCommGroup
attribute [-instance] Prod.normedSpace Prod.pseudoMetricSpaceMax
attribute [local instance] ERealFunction.prod_pseudoMetricSpace_l2
attribute [local instance] ERealFunction.prod_normedAddCommGroup_l2
attribute [local instance] ERealFunction.prod_normedSpace_l2
attribute [local instance] ERealFunction.prod_completeSpace_l2
attribute [local instance] ERealFunction.prod_innerProductSpace_l2

noncomputable section

namespace SetValuedOperator

variable {H : Type u} {K : Type v}
variable [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
variable [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]

/-- The normal cone to the graph of `L` in the `ℓ²` product: at the points `(x, L x)` it consists
of the vectors `(-L^* v, v)`, and it is empty elsewhere. -/
theorem mem_normalCone_graph_iff (L : H →L[ℝ] K) (x u : H) (y v : K) :
    (u, v) ∈ N[(L.toLinearMap.graph : Set (H × K))] (x, y) ↔ y = L x ∧ u = -L.adjoint v := by
  have hinner : ∀ (a u : H) (b v : K), ⟪((a, b) : H × K), (u, v)⟫_ℝ = ⟪a, u⟫_ℝ + ⟪b, v⟫_ℝ :=
    fun _ _ _ _ ↦ rfl
  constructor
  · rintro ⟨hxy, hsup⟩
    have hy : y = L x := (LinearMap.mem_graph_iff _ _).1 hxy
    refine ⟨hy, ?_⟩
    -- Testing with the graph points `(x + a, L (x + a))` bounds `⟪a, u + L^* v⟫` by `0`.
    have hle : ∀ a : H, ⟪a, u + L.adjoint v⟫_ℝ ≤ 0 := by
      intro a
      have hmem : ((a, L a) : H × K) ∈ (L.toLinearMap.graph : Set (H × K)) - {(x, y)} := by
        refine ⟨(x + a, L (x + a)), (LinearMap.mem_graph_iff _ _).2 rfl, (x, y), rfl, ?_⟩
        refine Prod.ext (add_sub_cancel_left x a) ?_
        change L (x + a) - y = L a
        rw [hy, map_add, add_sub_cancel_left]
      have h : ((⟪((a, L a) : H × K), (u, v)⟫_ℝ : ℝ) : EReal) ≤ 0 :=
        (le_sSup (Set.mem_image_of_mem
          (fun w : H × K ↦ ((⟪w, (u, v)⟫_ℝ : ℝ) : EReal)) hmem)).trans hsup
      rw [EReal.coe_nonpos, hinner] at h
      rwa [inner_add_right, ContinuousLinearMap.adjoint_inner_right]
    have hzero : u + L.adjoint v = 0 :=
      inner_self_eq_zero.1 (le_antisymm (hle _) real_inner_self_nonneg)
    exact eq_neg_of_add_eq_zero_left hzero
  · rintro ⟨rfl, rfl⟩
    refine ⟨(LinearMap.mem_graph_iff _ _).2 rfl, sSup_le ?_⟩
    rintro _ ⟨_, ⟨⟨a, b⟩, hab, _, rfl, rfl⟩, rfl⟩
    have hb : b = L a := (LinearMap.mem_graph_iff _ _).1 hab
    change ((⟪a - x, -L.adjoint v⟫_ℝ + ⟪b - L x, v⟫_ℝ : ℝ) : EReal) ≤ 0
    rw [hb, ← map_sub, inner_neg_right, ContinuousLinearMap.adjoint_inner_right, neg_add_cancel,
      EReal.coe_zero]

/-- Proposition 26.37 (1): a product-space primal solution for the normal-cone/graph reduction is
exactly a graph point `(x, L x)` whose first coordinate solves the primal inclusion from Problem
26.28. -/
theorem mem_primal_inclusion_solution_set_normalCone_graph_iff
    (z : H) (A : SetValuedOperator H H) (r : K) (B : SetValuedOperator K K)
    (L : H →L[ℝ] K) (x : H) (y : K) :
    (x, y) ∈
        primal_inclusion_solution_set
          (N[L.toLinearMap.graph])
          (A.addConst (-z) × B.translate r) ↔
      y = L x ∧ x ∈ composite_primal_inclusion_solution_set z A r B L := by
  rw [mem_primal_inclusion_solution_set, mem_composite_primal_inclusion_solution_set]
  constructor
  · intro h
    obtain ⟨⟨u, v⟩, huv, ⟨a, b⟩, ⟨ha, hb⟩, hsum⟩ := Set.mem_add.1 h
    obtain ⟨hy, hu⟩ := (mem_normalCone_graph_iff L x u y v).1 huv
    have ha' : a ∈ A.addConst (-z) x := ha
    rw [addConst_apply, Set.singleton_add] at ha'
    obtain ⟨a', ha', haa⟩ := ha'
    have haa' : -z + a' = a := haa
    have hua : u + a = 0 := congrArg Prod.fst hsum
    have hvb : v + b = 0 := congrArg Prod.snd hsum
    have hbv : v = -b := eq_neg_of_add_eq_zero_left hvb
    have hb' : b ∈ B (L x - r) := by
      rw [← hy]
      exact hb
    refine ⟨hy, Set.mem_add.2 ⟨a', ha', L.adjoint b, ⟨b, hb', rfl⟩, ?_⟩⟩
    rw [hu, hbv, map_neg, neg_neg, ← haa'] at hua
    rw [← sub_eq_zero, ← hua]
    abel
  · rintro ⟨rfl, h⟩
    obtain ⟨a', ha', _, ⟨b, hb, rfl⟩, hz⟩ := Set.mem_add.1 h
    refine Set.mem_add.2 ⟨(L.adjoint b, -b),
      (mem_normalCone_graph_iff L x _ _ _).2 ⟨rfl, by rw [map_neg, neg_neg]⟩,
      (-z + a', b), ⟨?_, hb⟩, ?_⟩
    · change -z + a' ∈ A.addConst (-z) x
      rw [addConst_apply, Set.singleton_add]
      exact ⟨a', ha', rfl⟩
    · refine Prod.ext ?_ (neg_add_cancel b)
      change L.adjoint b + (-z + a') = 0
      rw [← hz]
      abel

/-- Proposition 26.37 (2): a product-space dual solution for the normal-cone/graph reduction is
exactly a point `(-L† v, v)` whose second coordinate solves the dual inclusion from Problem
26.28. -/
theorem mem_dual_inclusion_solution_set_normalCone_graph_iff
    (z : H) (A : SetValuedOperator H H) (r : K) (B : SetValuedOperator K K)
    (L : H →L[ℝ] K) (u : H) (v : K) :
    (u, v) ∈
        dual_inclusion_solution_set
          (N[L.toLinearMap.graph])
          (A.addConst (-z) × B.translate r) ↔
      u = -L.adjoint v ∧ v ∈ composite_dual_inclusion_solution_set z A r B L := by
  rw [mem_dual_inclusion_solution_set, mem_composite_dual_inclusion_solution_set]
  constructor
  · intro h
    obtain ⟨p, hp, ⟨x, y⟩, hxy, hsum⟩ := Set.mem_add.1 h
    -- The two inverse values are opposite, so both operators are evaluated at `(x, y)`.
    have hp' : -p = (x, y) := (neg_eq_iff_add_eq_zero.2 hsum)
    have hnormal : (-u, -v) ∈ N[(L.toLinearMap.graph : Set (H × K))] (x, y) := by
      rw [← hp']
      exact hp
    obtain ⟨hy, hu⟩ := (mem_normalCone_graph_iff L x (-u) y (-v)).1 hnormal
    rw [map_neg, neg_neg, neg_eq_iff_eq_neg] at hu
    obtain ⟨hux, hvy⟩ : u ∈ A.addConst (-z) x ∧ v ∈ B (y - r) := hxy
    rw [addConst_apply, Set.singleton_add] at hux
    obtain ⟨a, ha, hau⟩ := hux
    have hau' : -z + a = u := hau
    refine ⟨hu, Set.mem_add.2 ⟨-L x, ⟨x, ?_, rfl⟩, L x - r, ?_, by abel⟩⟩
    · change z - L.adjoint v ∈ A x
      rwa [show z - L.adjoint v = a by rw [sub_eq_add_neg, ← hu, ← hau', add_neg_cancel_left]]
    · change v ∈ B (L x - r)
      rwa [← hy]
  · rintro ⟨rfl, h⟩
    obtain ⟨_, ⟨x, hx, rfl⟩, w, hw, hr⟩ := Set.mem_add.1 h
    have hr' : -L x + w = -r := hr
    have hwx : w = L x - r := by rw [sub_eq_add_neg, ← hr', add_neg_cancel_left]
    refine Set.mem_add.2 ⟨-(x, L x), ?_, (x, L x), ⟨?_, ?_⟩, neg_add_cancel _⟩
    · change -(-(x, L x)) ∈ (N[(L.toLinearMap.graph : Set (H × K))])⁻¹ (-(-L.adjoint v, v))
      rw [neg_neg, mem_inverse_iff]
      exact (mem_normalCone_graph_iff L x _ _ _).2 ⟨rfl, by
        change -(-L.adjoint v) = -L.adjoint (-v)
        rw [map_neg]⟩
    · change -L.adjoint v ∈ A.addConst (-z) x
      rw [addConst_apply, Set.singleton_add]
      refine ⟨z - L.adjoint v, hx, ?_⟩
      change -z + (z - L.adjoint v) = -L.adjoint v
      abel
    · change v ∈ B (L x - r)
      rw [← hwx]
      exact hw

end SetValuedOperator
