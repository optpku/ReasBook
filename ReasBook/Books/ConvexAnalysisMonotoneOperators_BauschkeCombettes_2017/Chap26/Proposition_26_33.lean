/-
Authors: Yifan Bai, Zichen Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@27b1884b425e21534fa998f6ea571f578671cc34:ReasBook/Books/ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017/README.md (Contributors).
-/

import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap23.Proposition_23_39
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap26.Problem_26_28
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap26.Problem_26_30
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap26.Proposition_26_32

open scoped InnerProductSpace Pointwise SetValuedOperator

universe u v

noncomputable section

namespace SetValuedOperator

variable {H : Type u} {K : Type v}
variable [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
variable [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]

section

variable (z : H) (A : SetValuedOperator H H) (r : K) (B : SetValuedOperator K K)
variable (L : H →L[ℝ] K)

local notation "𝓟" => composite_primal_inclusion_solution_set z A r B L
local notation "𝓓" => composite_dual_inclusion_solution_set z A r B L

/-- Proposition 26.33 (1): if `A` and `B` are maximally monotone, then the Kuhn--Tucker point
set `composite_kuhn_tucker_points z A r B L` is closed. -/
theorem composite_kuhn_tucker_points_isClosed
    (hA : Maximal IsMonotone A) (hB : Maximal IsMonotone B) :
    IsClosed (composite_kuhn_tucker_points z A r B L) := by
  -- The topology of the `ℓ²` product is the product topology.
  letI := ERealFunction.prod_normedAddCommGroup_l2 (H := H) (K := K)
  letI := ERealFunction.prod_innerProductSpace_l2 (H := H) (K := K)
  exact Maximal.zeros_isClosed
    (composite_kuhn_tucker_operator_add_skewCouplingMap_maximal z A r B L hA hB)

/-- Proposition 26.33 (2): if `A` and `B` are maximally monotone, then the Kuhn--Tucker point
set `composite_kuhn_tucker_points z A r B L` is convex. -/
theorem composite_kuhn_tucker_points_convex
    (hA : Maximal IsMonotone A) (hB : Maximal IsMonotone B) :
    Convex ℝ (composite_kuhn_tucker_points z A r B L) := by
  letI := ERealFunction.prod_normedAddCommGroup_l2 (H := H) (K := K)
  letI := ERealFunction.prod_innerProductSpace_l2 (H := H) (K := K)
  exact Maximal.zeros_convex
    (composite_kuhn_tucker_operator_add_skewCouplingMap_maximal z A r B L hA hB)

/-- Proposition 26.33 (3): every Kuhn--Tucker pair belongs to the product of the primal and dual
solution sets. -/
theorem composite_kuhn_tucker_points_subset_product_solution_sets :
    composite_kuhn_tucker_points z A r B L ⊆
      𝓟 ×ˢ 𝓓 := by
  rintro ⟨x, v⟩ hxv
  obtain ⟨hx, hv⟩ := (mem_composite_kuhn_tucker_points_iff z A r B L x v).1 hxv
  refine ⟨(mem_composite_primal_inclusion_solution_set z A r B L x).2 ?_,
    (mem_composite_dual_inclusion_solution_set z A r B L v).2 ?_⟩
  · exact Set.mem_add.2 ⟨z - L.adjoint v, hx, L.adjoint v, ⟨v, hv, rfl⟩, sub_add_cancel _ _⟩
  · refine Set.mem_add.2 ⟨-L x, ⟨x, hx, rfl⟩, L x - r, hv, ?_⟩
    abel

/-- Proposition 26.33 (4): the source projection `Q_ℋ : H × K → H` sends the Kuhn--Tucker set
onto the primal solution set; canonically, this is the image under `Prod.fst`. -/
theorem image_fst_composite_kuhn_tucker_points_eq_composite_primal_inclusion_solution_set :
    Prod.fst '' composite_kuhn_tucker_points z A r B L = 𝓟 := by
  refine Set.Subset.antisymm ?_ fun x hx ↦ ?_
  · rintro _ ⟨p, hp, rfl⟩
    exact (composite_kuhn_tucker_points_subset_product_solution_sets z A r B L hp).1
  · -- A primal solution comes with a dual vector `v ∈ B (L x - r)`.
    obtain ⟨a, ha, _, ⟨v, hv, rfl⟩, hz⟩ :=
      Set.mem_add.1 ((mem_composite_primal_inclusion_solution_set z A r B L x).1 hx)
    refine ⟨(x, v), (mem_composite_kuhn_tucker_points_iff z A r B L x v).2 ⟨?_, hv⟩, rfl⟩
    rwa [← hz, add_sub_cancel_right]

/-- Proposition 26.33 (5): the source projection `Q_𝒦 : H × K → K` sends the Kuhn--Tucker set
onto the dual solution set; canonically, this is the image under `Prod.snd`. -/
theorem image_snd_composite_kuhn_tucker_points_eq_composite_dual_inclusion_solution_set :
    Prod.snd '' composite_kuhn_tucker_points z A r B L = 𝓓 := by
  refine Set.Subset.antisymm ?_ fun v hv ↦ ?_
  · rintro _ ⟨p, hp, rfl⟩
    exact (composite_kuhn_tucker_points_subset_product_solution_sets z A r B L hp).2
  · -- A dual solution comes with a primal vector `x ∈ A⁻¹ (z - L^* v)`.
    obtain ⟨_, ⟨x, hx, rfl⟩, w, hw, hr⟩ :=
      Set.mem_add.1 ((mem_composite_dual_inclusion_solution_set z A r B L v).1 hv)
    refine ⟨(x, v), (mem_composite_kuhn_tucker_points_iff z A r B L x v).2 ⟨hx, ?_⟩, rfl⟩
    have hr' : -L x + w = -r := hr
    rwa [show L x - r = w by rw [sub_eq_add_neg, ← hr', add_neg_cancel_left]]

/-- Proposition 26.33 (6): the primal solution set is nonempty exactly when the Kuhn--Tucker
point set is nonempty. -/
theorem composite_primal_nonempty_iff_composite_kuhn_tucker_points_nonempty :
    (𝓟).Nonempty ↔
      (composite_kuhn_tucker_points z A r B L).Nonempty := by
  rw [← image_fst_composite_kuhn_tucker_points_eq_composite_primal_inclusion_solution_set,
    Set.image_nonempty]

/-- Proposition 26.33 (7): the Kuhn--Tucker point set is nonempty exactly when the dual solution
set is nonempty. -/
theorem composite_kuhn_tucker_points_nonempty_iff_composite_dual_nonempty :
    (composite_kuhn_tucker_points z A r B L).Nonempty ↔
      (𝓓).Nonempty := by
  rw [← image_snd_composite_kuhn_tucker_points_eq_composite_dual_inclusion_solution_set,
    Set.image_nonempty]

end

end SetValuedOperator
