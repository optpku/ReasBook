/-
Authors: Yifan Bai, Zichen Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@27b1884b425e21534fa998f6ea571f578671cc34:ReasBook/Books/ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017/README.md (Contributors).
-/

import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap16.Proposition_16_44
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap24.Example_24_35
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap24.Proposition_24_8

open scoped InnerProductSpace Pointwise

namespace ERealFunction

noncomputable section

section RealLine

/-- The hinge loss `ξ ↦ max 0 (1 - ξ)` as an `]-∞,+∞]`-valued function. -/
def hingeLossFunction : ℝ → Set.Ioi (⊥ : EReal) :=
  fun ξ ↦ positivePartFunction (1 - ξ)

/-- Companion to Example 24.36: the hinge loss is the translated reflection of the scalar
positive-part function from Example 24.35. -/
theorem hingeLossFunction_eq_translateSub_reverse_positivePartFunction :
    hingeLossFunction = fun ξ : ℝ ↦ Function.reverse positivePartFunction (ξ - 1) := by
  funext ξ
  simp [hingeLossFunction]

/-- Evaluating `hingeLossFunction` recovers the source formula `max 0 (1 - ξ)`. -/
@[simp] theorem hingeLossFunction_apply (ξ : ℝ) :
    (hingeLossFunction ξ : EReal) = ((max 0 (1 - ξ) : ℝ) : EReal) := by
  rw [hingeLossFunction]
  change (((1 - ξ)⁺ : ℝ) : EReal) = ((max 0 (1 - ξ) : ℝ) : EReal)
  by_cases hξ : 0 ≤ 1 - ξ
  · rw [posPart_eq_self.2 hξ, max_eq_right hξ]
  · have hξ' : 1 - ξ ≤ 0 := le_of_not_ge hξ
    rw [posPart_eq_zero.2 hξ', max_eq_left hξ']

/-- Example 24.36 (1): the hinge loss is the distance to the closed half-line `[1, +∞[`. -/
theorem hingeLossFunction_eq_distance_Ici_one :
    hingeLossFunction =
      (fun ξ : ℝ ↦ Metric.infDist ξ (Set.Ici (1 : ℝ))).toEReal := by
  funext ξ
  apply Subtype.ext
  rw [hingeLossFunction_apply]
  change ((max 0 (1 - ξ) : ℝ) : EReal) =
      ((Metric.infDist ξ (Set.Ici (1 : ℝ)) : ℝ) : EReal)
  by_cases hξ : ξ ≤ 1
  · have hdist : Metric.infDist ξ (Set.Ici (1 : ℝ)) = 1 - ξ := by
      refine le_antisymm ?_ ?_
      · have hle :
            Metric.infDist ξ (Set.Ici (1 : ℝ)) ≤ dist ξ (1 : ℝ) :=
          Metric.infDist_le_dist_of_mem (show (1 : ℝ) ∈ Set.Ici (1 : ℝ) by simp)
        simpa [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hξ)] using hle
      · rw [Metric.le_infDist ⟨1, by simp⟩]
        intro y hy
        have hy' : 1 ≤ y := hy
        have hξy_nonpos : ξ - y ≤ 0 := sub_nonpos.mpr (le_trans hξ hy')
        have hbound : 1 - ξ ≤ |ξ - y| := by
          simpa [abs_of_nonpos hξy_nonpos] using sub_le_sub_right hy' ξ
        simpa [Real.dist_eq] using hbound
    rw [hdist, max_eq_right (sub_nonneg.mpr hξ)]
  · have hξ' : 1 < ξ := lt_of_not_ge hξ
    have hdist : Metric.infDist ξ (Set.Ici (1 : ℝ)) = 0 := by
      exact Metric.infDist_zero_of_mem (show ξ ∈ Set.Ici (1 : ℝ) by exact le_of_lt hξ')
    rw [hdist, max_eq_left (by linarith)]

/-- The scalar hinge loss belongs to `Γ₀(ℝ)`. -/
theorem hingeLossFunction_mem_gammaZero :
    hingeLossFunction ∈ Γ₀(ℝ) := by
  have hpositivePartReverse : Function.reverse positivePartFunction ∈ Γ₀(ℝ) := by
    let e : ℝ ≃L[ℝ] ℝ := ContinuousLinearEquiv.neg ℝ
    have hfun : positivePartFunction ∘ e = Function.reverse positivePartFunction := rfl
    rw [← hfun]
    exact mem_gammaZero_comp_continuousLinearEquiv positivePartFunction_mem_gammaZero e
  rw [hingeLossFunction_eq_translateSub_reverse_positivePartFunction]
  simpa using translateSub_mem_gammaZero hpositivePartReverse (1 : ℝ)

/-- Example 24.36 (2): for `γ ∈ ℝ_{++}`, the proximity operator of `γ φ` is the three-branch
formula `(24.68)`. -/
theorem prox_hingeLossFunction_eq_piecewise (γ : PosReal) :
    Prox[γ, hingeLossFunction, hingeLossFunction_mem_gammaZero] =
      fun ξ : ℝ ↦
        if ξ < 1 - (γ : ℝ) then ξ + (γ : ℝ)
        else if 1 - (γ : ℝ) ≤ ξ ∧ ξ ≤ 1 then 1
        else ξ := by
  have hγ : 0 < (γ : ℝ) := γ.2
  funext ξ
  symm
  -- Proposition 16.44 turns the claim into a real subgradient inequality for `γ φ`.
  have hreduce : ∀ p : ℝ, (∀ y : ℝ, (y - p) * (ξ - p) + (γ : ℝ) * max 0 (1 - p) ≤
      (γ : ℝ) * max 0 (1 - y)) →
        p = Prox[γ, hingeLossFunction, hingeLossFunction_mem_gammaZero] ξ := by
    intro p hp
    refine (eq_proximityOperator_iff_sub_mem_subdifferential
      (smul_mem_gammaZero _ hingeLossFunction_mem_gammaZero γ) ξ p).2 ?_
    rw [mem_subdifferential_iff]
    intro y
    change ((⟪y - p, ξ - p⟫_ℝ : ℝ) : EReal) + ((γ : ℝ) : EReal) * (hingeLossFunction p : EReal) ≤
      ((γ : ℝ) : EReal) * (hingeLossFunction y : EReal)
    rw [hingeLossFunction_apply, hingeLossFunction_apply, ← EReal.coe_mul, ← EReal.coe_mul,
      ← EReal.coe_add, EReal.coe_le_coe_iff, RCLike.inner_apply, conj_trivial, mul_comm (ξ - p)]
    exact hp y
  by_cases hleft : ξ < 1 - (γ : ℝ)
  · -- Left of the kink the slope of the hinge loss is `-1`.
    rw [if_pos hleft]
    refine hreduce _ fun y ↦ ?_
    rw [max_eq_right (by linarith : (0 : ℝ) ≤ 1 - (ξ + (γ : ℝ)))]
    nlinarith [mul_le_mul_of_nonneg_left (le_max_right (0 : ℝ) (1 - y)) hγ.le]
  · rw [if_neg hleft]
    have hleft' : 1 - (γ : ℝ) ≤ ξ := not_lt.1 hleft
    by_cases hmid : 1 - (γ : ℝ) ≤ ξ ∧ ξ ≤ 1
    · -- At the kink every slope in `[-1,0]` is allowed.
      rw [if_pos hmid]
      refine hreduce _ fun y ↦ ?_
      rw [sub_self, max_self, mul_zero, add_zero]
      rcases le_total y 1 with hy | hy
      · rw [max_eq_right (by linarith : (0 : ℝ) ≤ 1 - y)]
        nlinarith [mul_nonneg (sub_nonneg.2 hy) (by linarith : 0 ≤ ξ - (1 - (γ : ℝ)))]
      · rw [max_eq_left (by linarith : 1 - y ≤ (0 : ℝ)), mul_zero]
        exact mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith [hmid.2])
    · -- Right of the kink the hinge loss is locally constant.
      rw [if_neg hmid]
      have hright : 1 < ξ := not_le.1 fun h ↦ hmid ⟨hleft', h⟩
      refine hreduce _ fun y ↦ ?_
      rw [sub_self, mul_zero, zero_add, max_eq_left (by linarith : 1 - ξ ≤ (0 : ℝ))]
      exact mul_le_mul_of_nonneg_left (le_max_left _ _) hγ.le

end RealLine

end

end ERealFunction
