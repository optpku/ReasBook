/-
Authors: Yifan Bai, Zichen Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@27b1884b425e21534fa998f6ea571f578671cc34:ReasBook/Books/ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017/README.md (Contributors).
-/

import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap26.Problem_26_35
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap26.Theorem_26_34

open Filter
open scoped BigOperators InnerProductSpace Pointwise SetValuedOperator Topology

universe u v

noncomputable section

namespace SetValuedOperator

open ContinuousLinearMap
open ERealFunction

variable {I : Type v} {H : Type u} {K : I → Type u}
variable [Fintype I]
variable [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
variable [∀ i, NormedAddCommGroup (K i)] [∀ i, InnerProductSpace ℝ (K i)]
variable [∀ i, CompleteSpace (K i)]

omit [CompleteSpace H] [∀ i, CompleteSpace (K i)] in
/-- Helper for Corollary 26.36: the assembled operator `x ↦ (Lᵢ x)ᵢ` has norm at most
`√(∑ᵢ ‖Lᵢ‖²)`. -/
private theorem norm_toLpOperator_le (L : ∀ i, H →L[ℝ] K i) :
    ‖toLpOperator L‖ ≤ Real.sqrt (∑ i, ‖L i‖ ^ 2) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun x ↦ ?_
  have hsq : ‖toLpOperator L x‖ ^ 2 = ∑ i, ‖L i x‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, lp.inner_eq_tsum, tsum_fintype]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [toLpOperator_apply, real_inner_self_eq_norm_sq]
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 ?_
  rw [hsq, mul_pow, Real.sq_sqrt (by positivity), Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) ((L i).le_opNorm x) 2

omit [CompleteSpace H] [∀ i, CompleteSpace (K i)] in
/-- Helper for Corollary 26.36: the source step-size bound implies the bound of Theorem 26.34 for
the assembled operator. -/
private theorem lt_one_div_norm_toLpOperator (L : ∀ i, H →L[ℝ] K i) {γ : ℝ} (hγ : 0 < γ)
    (hγ_lt : γ < (1 : ℝ) / Real.sqrt (∑ i, ‖L i‖ ^ 2)) : γ < 1 / ‖toLpOperator L‖ := by
  refine hγ_lt.trans_le (one_div_le_one_div_of_le ?_ (norm_toLpOperator_le L))
  -- If the assembled operator vanished, then so would every `Lᵢ` and the source bound.
  refine norm_pos_iff.2 fun hzero ↦ ?_
  have hL : ∀ i, L i = 0 := fun i ↦ by
    ext x
    rw [← toLpOperator_apply L x i, hzero]
    rfl
  have hsum : ∑ i, ‖L i‖ ^ 2 = 0 := Finset.sum_eq_zero fun i _ ↦ by
    rw [hL i, norm_zero, zero_pow two_ne_zero]
  rw [hsum, Real.sqrt_zero, div_zero] at hγ_lt
  exact lt_asymm hγ hγ_lt

/-- Corollary 26.36 (1): under the source range assumption `(26.102)` and the finite-family
forward-backward-forward recursion `(26.103)`, the primal residuals `x_n - p_{1,n}` converge
strongly to `0`. -/
theorem finite_family_compositeForwardBackwardForward_primalResidual_tendsto_zero
    (z : H) (A : SetValuedOperator H H) (r : lp K 2)
    (B : ∀ i, SetValuedOperator (K i) (K i))
    (L : ∀ i, H →L[ℝ] K i)
    (hA_max : Maximal IsMonotone A)
    (hB_max : ∀ i, Maximal IsMonotone (B i))
    (hz :
      z ∈ SetValuedOperator.range
        (A + (toLpOperator L).adjointImage ((familyOperator B).translate r)))
    (γ : PosReal)
    (hγ_lt : (γ : ℝ) < (1 : ℝ) / Real.sqrt (∑ i, ‖L i‖ ^ 2))
    (JγM : H × lp K 2 → H × lp K 2)
    (hJγM :
      JγM.toSetValuedOperator =
        J[((γ : ℝ) • composite_kuhn_tucker_operator z A r (familyOperator B))])
    (x0 : H) (v0 : lp K 2) :
    Tendsto
      (fun n ↦
        compositeForwardBackwardForwardPrimalIteration
            z A r (familyOperator B) (toLpOperator L) γ JγM x0 v0 n -
          compositeForwardBackwardForwardPrimalResolventSequence
            z A r (familyOperator B) (toLpOperator L) γ JγM x0 v0 n)
      atTop (𝓝 (0 : H)) :=
  compositeForwardBackwardForward_primalResidual_tendsto_zero z A r (familyOperator B)
    (toLpOperator L) hA_max (familyOperator_maximal_of_maximal B hB_max) hz γ
    (lt_one_div_norm_toLpOperator L γ.2 hγ_lt) JγM hJγM x0 v0

/-- Corollary 26.36 (2): under the source range assumption `(26.102)` and the finite-family
forward-backward-forward recursion `(26.103)`, every dual residual `v_{i,n} - p_{2,i,n}`
converges strongly to `0`. -/
theorem finite_family_compositeForwardBackwardForward_dualResidual_tendsto_zero
    (z : H) (A : SetValuedOperator H H) (r : lp K 2)
    (B : ∀ i, SetValuedOperator (K i) (K i))
    (L : ∀ i, H →L[ℝ] K i)
    (hA_max : Maximal IsMonotone A)
    (hB_max : ∀ i, Maximal IsMonotone (B i))
    (hz :
      z ∈ SetValuedOperator.range
        (A + (toLpOperator L).adjointImage ((familyOperator B).translate r)))
    (γ : PosReal)
    (hγ_lt : (γ : ℝ) < (1 : ℝ) / Real.sqrt (∑ i, ‖L i‖ ^ 2))
    (JγM : H × lp K 2 → H × lp K 2)
    (hJγM :
      JγM.toSetValuedOperator =
        J[((γ : ℝ) • composite_kuhn_tucker_operator z A r (familyOperator B))])
    (x0 : H) (v0 : lp K 2) :
    ∀ i : I,
      Tendsto
        (fun n ↦
          compositeForwardBackwardForwardDualIteration
              z A r (familyOperator B) (toLpOperator L) γ JγM x0 v0 n i -
            compositeForwardBackwardForwardDualResolventSequence
              z A r (familyOperator B) (toLpOperator L) γ JγM x0 v0 n i)
        atTop (𝓝 (0 : K i)) := by
  intro i
  have hdual := compositeForwardBackwardForward_dualResidual_tendsto_zero z A r (familyOperator B)
    (toLpOperator L) hA_max (familyOperator_maximal_of_maximal B hB_max) hz γ
    (lt_one_div_norm_toLpOperator L γ.2 hγ_lt) JγM hJγM x0 v0
  -- Each coordinate is bounded by the norm of the whole family.
  refine squeeze_zero_norm (fun n ↦ ?_) (tendsto_zero_iff_norm_tendsto_zero.1 hdual)
  exact lp.norm_apply_le_norm two_ne_zero (compositeForwardBackwardForwardDualIteration
    z A r (familyOperator B) (toLpOperator L) γ JγM x0 v0 n -
      compositeForwardBackwardForwardDualResolventSequence
        z A r (familyOperator B) (toLpOperator L) γ JγM x0 v0 n) i

/-- Corollary 26.36 (3): under `(26.102)` and `(26.103)`, there exists a weak-limit solution
pair `(x̄, v̄)` whose components solve the finite-family primal and dual inclusions, satisfy the
source inclusion relations, and attract `x_n` and `v_{i,n}` weakly. -/
theorem finite_family_compositeForwardBackwardForward_exists_weakLimit_solution
    (z : H) (A : SetValuedOperator H H) (r : lp K 2)
    (B : ∀ i, SetValuedOperator (K i) (K i))
    (L : ∀ i, H →L[ℝ] K i)
    (hA_max : Maximal IsMonotone A)
    (hB_max : ∀ i, Maximal IsMonotone (B i))
    (hz :
      z ∈ SetValuedOperator.range
        (A + (toLpOperator L).adjointImage ((familyOperator B).translate r)))
    (γ : PosReal)
    (hγ_lt : (γ : ℝ) < (1 : ℝ) / Real.sqrt (∑ i, ‖L i‖ ^ 2))
    (JγM : H × lp K 2 → H × lp K 2)
    (hJγM :
      JγM.toSetValuedOperator =
        J[((γ : ℝ) • composite_kuhn_tucker_operator z A r (familyOperator B))])
    (x0 : H) (v0 : lp K 2) :
    ∃ xbar : H, ∃ vbar : lp K 2,
      xbar ∈ finite_family_composite_primal_inclusion_solution_set z A r B L ∧
      vbar ∈ finite_family_composite_dual_inclusion_solution_set z A r B L ∧
      z - ∑ i, (L i).adjoint (vbar i) ∈ A xbar ∧
      Tendsto
        (fun n ↦
          toWeakSpace ℝ H
            (compositeForwardBackwardForwardPrimalIteration
              z A r (familyOperator B) (toLpOperator L) γ JγM x0 v0 n))
        atTop (𝓝 (toWeakSpace ℝ H xbar)) ∧
      (∀ i : I, L i xbar - r i ∈ (B i)⁻¹ (vbar i)) ∧
      ∀ i : I,
        Tendsto
          (fun n ↦
            toWeakSpace ℝ (K i)
              (compositeForwardBackwardForwardDualIteration
                z A r (familyOperator B) (toLpOperator L) γ JγM x0 v0 n i))
          atTop
          (𝓝 (toWeakSpace ℝ (K i) (vbar i))) := by
  obtain ⟨xbar, vbar, hkt, hx, hv⟩ :=
    compositeForwardBackwardForward_tendsto_weakly_to_kuhnTuckerPair z A r (familyOperator B)
      (toLpOperator L) hA_max (familyOperator_maximal_of_maximal B hB_max) hz γ
      (lt_one_div_norm_toLpOperator L γ.2 hγ_lt) JγM hJγM x0 v0
  have hsol := composite_kuhn_tucker_points_subset_product_solution_sets z A r (familyOperator B)
    (toLpOperator L) hkt
  obtain ⟨hA, hB⟩ :=
    (mem_composite_kuhn_tucker_points_iff z A r (familyOperator B) (toLpOperator L) xbar vbar).1 hkt
  have hBi : ∀ i, L i xbar - r i ∈ (B i)⁻¹ (vbar i) := fun i ↦ by
    have hi : vbar i ∈ B i ((toLpOperator L xbar - r) i) := hB i
    rw [mem_inverse_iff]
    rwa [lp.coeFn_sub, Pi.sub_apply, toLpOperator_apply] at hi
  refine ⟨xbar, vbar, hsol.1, fun i ↦ ?_, ?_, hx, hBi, fun i ↦ ?_⟩
  · exact Set.mem_add.2 ⟨-L i xbar, ⟨xbar, hA, rfl⟩, L i xbar - r i, hBi i, by abel⟩
  · rwa [toLpOperator_adjoint_apply_eq_sum] at hA
  · -- Coordinate evaluation is a continuous linear map, hence weakly continuous.
    exact ((WeakSpace.map (lp.evalCLM ℝ K 2 i)).continuous.tendsto _).comp hv

end SetValuedOperator
