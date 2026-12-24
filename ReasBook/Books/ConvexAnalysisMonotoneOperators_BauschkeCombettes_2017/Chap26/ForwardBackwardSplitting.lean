/-
Authors: Yifan Bai, Zichen Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@27b1884b425e21534fa998f6ea571f578671cc34:ReasBook/Books/ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017/README.md (Contributors).
-/

import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap04.Definition_4_10
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap04.Definition_4_33
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap04.Proposition_4_35
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap23.ResolventRealizer
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap26.Text_26_0_1

open Function
open scoped InnerProductSpace Pointwise Set SetValuedOperator
open ERealFunction

universe u

namespace SetValuedOperator

noncomputable section

section HilbertComplete

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- The forward-backward splitting operator `T_{γA,γB} = J_{γA} ∘ (Id - γ B)` for a
single-valued `B`. -/
def forwardBackwardSplittingOperator
    (A : SetValuedOperator H H) (hA : Maximal IsMonotone A) (B : H → H) (γ : PosReal) : H → H :=
  fun x ↦ resolventMap A hA γ (x - (γ : ℝ) • B x)

/-- The forward-backward splitting operator acts by `x ↦ J_{γA}(x - γ B x)`. -/
theorem forwardBackwardSplittingOperator_apply
    (A : SetValuedOperator H H) (hA : Maximal IsMonotone A) (B : H → H) (γ : PosReal) (x : H) :
    forwardBackwardSplittingOperator A hA B γ x =
      resolventMap A hA γ (x - (γ : ℝ) • B x) := rfl

/-- Helper: `p = J_{γA} z` lies on the graph of `A` together with the scaled residual
`γ⁻¹ • (z - p)`. -/
private theorem inv_smul_sub_resolventMap_mem
    (A : SetValuedOperator H H) (hA : Maximal IsMonotone A) (γ : PosReal) (z : H) :
    (γ : ℝ)⁻¹ • (z - resolventMap A hA γ z) ∈ A (resolventMap A hA γ z) := by
  have h : resolventMap A hA γ z ∈ J[((γ : ℝ) • A)] z := by
    rw [resolvent_smul_eq_singleton_resolventMap_of_maximal A hA γ z]
    exact Set.mem_singleton _
  exact (mem_resolvent_smul_iff_mem_graph A γ z _).1 h

/-- If `A` is maximally monotone and `B : H → H` is single-valued, then the primal solution set
is the fixed-point set of the forward-backward splitting operator `T_{γA,γB}`. -/
theorem primal_inclusion_solution_set_eq_fixedPoints_forwardBackwardSplittingOperator
    (A : SetValuedOperator H H) (hA : Maximal IsMonotone A) (B : H → H) (γ : PosReal) :
    primal_inclusion_solution_set A B.toSetValuedOperator =
      fixedPoints (forwardBackwardSplittingOperator A hA B γ) := by
  ext x
  -- Both conditions say that `-B x ∈ A x`.
  have hzero : (0 : H) ∈ A x + B.toSetValuedOperator x ↔ -B x ∈ A x := by
    rw [Function.toSetValuedOperator_apply, Set.mem_add]
    constructor
    · rintro ⟨u, hu, v, hv, huv⟩
      obtain rfl : v = B x := hv
      rwa [← eq_neg_of_add_eq_zero_left huv]
    · intro h
      exact ⟨-B x, h, B x, rfl, neg_add_cancel _⟩
  have hfixed : resolventMap A hA γ (x - (γ : ℝ) • B x) = x ↔ -B x ∈ A x := by
    have hmem : resolventMap A hA γ (x - (γ : ℝ) • B x) = x ↔
        x ∈ J[((γ : ℝ) • A)] (x - (γ : ℝ) • B x) := by
      rw [resolvent_smul_eq_singleton_resolventMap_of_maximal A hA γ, Set.mem_singleton_iff,
        eq_comm]
    have hresidual : (γ : ℝ)⁻¹ • (x - (γ : ℝ) • B x - x) = -B x := by
      rw [sub_sub_cancel_left, smul_neg, smul_smul, inv_mul_cancel₀ γ.2.ne', one_smul]
    rw [hmem, mem_resolvent_smul_iff_mem_graph, hresidual]
    exact Iff.rfl
  exact hzero.trans hfixed.symm

/-- If `B` is `β`-cocoercive on `H` and `γ ∈ ]0, 2β[`, then the forward-backward splitting
operator `T_{γA,γB}` is `(2β) / (4β - γ)`-averaged. -/
theorem forwardBackwardSplittingOperator_averaged_of_cocoercive
    (A : SetValuedOperator H H) (hA : Maximal IsMonotone A) (B : H → H) (β γ : PosReal)
    (hB : CocoerciveOn (β : ℝ) (Set.univ : Set H) (fun x ↦ B x))
    (hγ : (γ : ℝ) < 2 * (β : ℝ)) :
    Averaged
      (2 * (β : ℝ) / (4 * (β : ℝ) - (γ : ℝ)))
      (forwardBackwardSplittingOperator A hA B γ) := by
  have hβ : 0 < (β : ℝ) := β.2
  have hγ₀ : 0 < (γ : ℝ) := γ.2
  have hden : 0 < 4 * (β : ℝ) - (γ : ℝ) := by linarith
  have hα : 2 * (β : ℝ) / (4 * (β : ℝ) - (γ : ℝ)) ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨by positivity, (div_lt_one hden).2 (by linarith)⟩
  have hratio :
      (1 - 2 * (β : ℝ) / (4 * (β : ℝ) - (γ : ℝ))) / (2 * (β : ℝ) / (4 * (β : ℝ) - (γ : ℝ))) =
        1 - (γ : ℝ) / (2 * (β : ℝ)) := by
    have h2β : 2 * (β : ℝ) ≠ 0 := by positivity
    rw [one_sub_div hden.ne', div_div_div_cancel_right₀ hden.ne', one_sub_div h2β]
    congr 1
    ring
  rw [averaged_iff_averagedWith_univ, averagedWith_iff_residual_sqnorm_ineq hα, hratio]
  rintro ⟨x, hx⟩ ⟨y, hy⟩
  let p : H := forwardBackwardSplittingOperator A hA B γ x
  let q : H := forwardBackwardSplittingOperator A hA B γ y
  let b : H := B x - B y
  let r : H := (x - p) - (y - q)
  change ‖p - q‖ ^ 2 ≤ ‖x - y‖ ^ 2 - (1 - (γ : ℝ) / (2 * (β : ℝ))) * ‖r‖ ^ 2
  have hxy : x - y = (p - q) + r := by
    simp only [r]
    abel
  -- Monotonicity of `A` at the two resolvent points.
  have hmono : 0 ≤ ⟪p - q, r⟫_ℝ - (γ : ℝ) * ⟪p - q, b⟫_ℝ := by
    have h₁ : 0 ≤ ⟪p - q, (γ : ℝ)⁻¹ • (x - (γ : ℝ) • B x - p) -
        (γ : ℝ)⁻¹ • (y - (γ : ℝ) • B y - q)⟫_ℝ :=
      hA.1 (inv_smul_sub_resolventMap_mem A hA γ (x - (γ : ℝ) • B x))
        (inv_smul_sub_resolventMap_mem A hA γ (y - (γ : ℝ) • B y))
    have h₂ : (γ : ℝ)⁻¹ • (x - (γ : ℝ) • B x - p) - (γ : ℝ)⁻¹ • (y - (γ : ℝ) • B y - q) =
        (γ : ℝ)⁻¹ • (r - (γ : ℝ) • b) := by
      rw [← smul_sub]
      congr 1
      simp only [r, b, smul_sub]
      abel
    rw [h₂, inner_smul_right, inner_sub_right, inner_smul_right] at h₁
    exact nonneg_of_mul_nonneg_right h₁ (inv_pos.2 hγ₀)
  -- Cocoercivity of `B`, split along `x - y = (p - q) + r`.
  have hcoco : (β : ℝ) * ‖b‖ ^ 2 ≤ ⟪p - q, b⟫_ℝ + ⟪r, b⟫_ℝ := by
    have h₁ : (β : ℝ) * ‖b‖ ^ 2 ≤ ⟪x - y, b⟫_ℝ := hB.2 ⟨x, hx⟩ ⟨y, hy⟩
    rwa [hxy, inner_add_left] at h₁
  have hnorm : ‖x - y‖ ^ 2 = ‖p - q‖ ^ 2 + 2 * ⟪p - q, r⟫_ℝ + ‖r‖ ^ 2 := by
    rw [hxy]
    exact norm_add_sq_real _ _
  -- The remaining terms form a square.
  have hsquare : 0 ≤ 2 * (γ : ℝ) * (β : ℝ) * ‖b‖ ^ 2 - 2 * (γ : ℝ) * ⟪r, b⟫_ℝ +
      (γ : ℝ) / (2 * (β : ℝ)) * ‖r‖ ^ 2 := by
    have h₁ : ‖(2 * (β : ℝ)) • b - r‖ ^ 2 =
        4 * (β : ℝ) ^ 2 * ‖b‖ ^ 2 - 4 * (β : ℝ) * ⟪r, b⟫_ℝ + ‖r‖ ^ 2 := by
      rw [norm_sub_sq_real, norm_smul, Real.norm_of_nonneg (by positivity), real_inner_smul_left,
        real_inner_comm]
      ring
    have h₂ : 2 * (γ : ℝ) * (β : ℝ) * ‖b‖ ^ 2 - 2 * (γ : ℝ) * ⟪r, b⟫_ℝ +
        (γ : ℝ) / (2 * (β : ℝ)) * ‖r‖ ^ 2 =
        (γ : ℝ) / (2 * (β : ℝ)) * ‖(2 * (β : ℝ)) • b - r‖ ^ 2 := by
      rw [h₁]
      field_simp
      ring
    rw [h₂]
    positivity
  have hscaled := mul_le_mul_of_nonneg_left hcoco hγ₀.le
  rw [hnorm]
  nlinarith [hmono, hscaled, hsquare]

end HilbertComplete

end

end SetValuedOperator
