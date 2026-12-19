/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap06.Definition_6_38
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap06.Definition_6_39
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap06.Definition_6_40
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap06.Definition_6_31
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap06.Theorem_6_4
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap06.Text_6_2_1_Implementability_Assumptions_for_Primal_Dual_Structure

noncomputable section

open scoped ConstrainedArgmin

universe u v

/- Theorem 6.2.3, equations (6.2.35)–(6.2.36). -/

namespace StronglyConvexDualUpdate

section Updates

section DualUpdates

variable {E₁ : Type u} {E₂ : Type v}
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]

/-- The reduced dual smoothing parameter `μ₂⁺ = (1 - τ) μ₂`. -/
def reducedDualSmoothing (μ₂ τ : ℝ) : ℝ :=
  (1 - τ) * μ₂

/-- Expanding `reducedDualSmoothing` recovers the formula `μ₂⁺ = (1 - τ) μ₂`. -/
theorem reducedDualSmoothing_def (μ₂ τ : ℝ) :
    reducedDualSmoothing μ₂ τ = (1 - τ) * μ₂ :=
  rfl

/-- The intermediate dual point `\hat u = (1 - τ) \bar u + τ u_{μ₂}(\bar x)`. -/
def predictedDualPoint
    {Q₁ : Set E₁} {Q₂ : Set E₂}
    (hQ₂ : Convex ℝ Q₂) (uμ₂ : Q₁ → Q₂)
    (xBar : Q₁) (uBar : Q₂) (τ : ℝ)
    (hτ : τ ∈ Set.Icc (0 : ℝ) 1) : Q₂ :=
  ⟨(1 - τ) • (uBar : E₂) + τ • (uμ₂ xBar : E₂),
    by
      have hu :
          (uBar : E₂) + τ • ((uμ₂ xBar : Q₂) - (uBar : E₂)) ∈ Q₂ :=
        hQ₂.add_smul_sub_mem uBar.property (uμ₂ xBar).property hτ
      simpa [sub_eq_add_neg, add_comm, add_left_comm, add_assoc, smul_add, add_smul] using hu⟩

/-- Expanding `predictedDualPoint` recovers
`\hat u = (1 - τ) \bar u + τ u_{μ₂}(\bar x)`. -/
@[simp] theorem predictedDualPoint_val
    {Q₁ : Set E₁} {Q₂ : Set E₂}
    (hQ₂ : Convex ℝ Q₂) (uμ₂ : Q₁ → Q₂)
    (xBar : Q₁) (uBar : Q₂) (τ : ℝ)
    (hτ : τ ∈ Set.Icc (0 : ℝ) 1) :
    (predictedDualPoint hQ₂ uμ₂ xBar uBar τ hτ : E₂) =
      (1 - τ) • (uBar : E₂) + τ • (uμ₂ xBar : E₂) :=
  rfl

/-- The updated dual point `\bar u_+ = V(\hat u)`. -/
def updatedDualPoint
    {Q₁ : Set E₁} {Q₂ : Set E₂}
    (hQ₂ : Convex ℝ Q₂) (uμ₂ : Q₁ → Q₂) (V : Q₂ → Q₂)
    (xBar : Q₁) (uBar : Q₂) (τ : ℝ)
    (hτ : τ ∈ Set.Icc (0 : ℝ) 1) : Q₂ :=
  V (predictedDualPoint hQ₂ uμ₂ xBar uBar τ hτ)

/-- Expanding `updatedDualPoint` recovers `\bar u_+ = V(\hat u)`. -/
@[simp] theorem updatedDualPoint_val
    {Q₁ : Set E₁} {Q₂ : Set E₂}
    (hQ₂ : Convex ℝ Q₂) (uμ₂ : Q₁ → Q₂) (V : Q₂ → Q₂)
    (xBar : Q₁) (uBar : Q₂) (τ : ℝ)
    (hτ : τ ∈ Set.Icc (0 : ℝ) 1) :
    (updatedDualPoint hQ₂ uμ₂ V xBar uBar τ hτ : E₂) =
      V (predictedDualPoint hQ₂ uμ₂ xBar uBar τ hτ) :=
  rfl

end DualUpdates

section PrimalUpdate

variable {E₁ : Type u} {E₂ : Type v}
  [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]

/-- The updated primal point `\bar x_+ = (1 - τ) \bar x + τ x₀(\hat u)`. -/
def updatedPrimalPoint
    {Q₁ : Set E₁} {Q₂ : Set E₂}
    (hQ₁ : Convex ℝ Q₁) (hQ₂ : Convex ℝ Q₂)
    (x₀ : Q₂ → Q₁) (uμ₂ : Q₁ → Q₂)
    (xBar : Q₁) (uBar : Q₂) (τ : ℝ)
    (hτ : τ ∈ Set.Icc (0 : ℝ) 1) : Q₁ :=
  ⟨(1 - τ) • (xBar : E₁) +
      τ •
        (x₀ (predictedDualPoint hQ₂ uμ₂ xBar uBar τ hτ) : E₁),
    by
      let uHat := predictedDualPoint hQ₂ uμ₂ xBar uBar τ hτ
      have hx :
          (xBar : E₁) + τ • ((x₀ uHat : Q₁) - (xBar : E₁)) ∈ Q₁ :=
        hQ₁.add_smul_sub_mem xBar.property (x₀ uHat).property hτ
      simpa [uHat, sub_eq_add_neg, add_comm, add_left_comm, add_assoc, smul_add, add_smul]
        using hx⟩

/-- Expanding `updatedPrimalPoint` recovers
`\bar x_+ = (1 - τ) \bar x + τ x₀(\hat u)`. -/
@[simp] theorem updatedPrimalPoint_val
    {Q₁ : Set E₁} {Q₂ : Set E₂}
    (hQ₁ : Convex ℝ Q₁) (hQ₂ : Convex ℝ Q₂)
    (x₀ : Q₂ → Q₁) (uμ₂ : Q₁ → Q₂)
    (xBar : Q₁) (uBar : Q₂) (τ : ℝ)
    (hτ : τ ∈ Set.Icc (0 : ℝ) 1) :
    (updatedPrimalPoint hQ₁ hQ₂ x₀ uμ₂ xBar uBar τ hτ : E₁) =
      (1 - τ) • (xBar : E₁) +
        τ • (x₀ (predictedDualPoint hQ₂ uμ₂ xBar uBar τ hτ) : E₁) :=
  rfl

end PrimalUpdate

end Updates

section Theorem

variable {E₁ : Type u} {E₂ : Type v}
  [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [CompleteSpace E₁]
  [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [CompleteSpace E₂]

/-- Helper for Theorem 6.2.3: the updated dual point `V(\hat u)` maximizes the adjoint-gradient
quadratic model based at the predicted dual point `\hat u`. -/
theorem updatedDualPoint_isMaxOn
    {Q₁ : Set E₁} {Q₂ : Set E₂} {φ : E₂ → ℝ} {Lphi : ℝ}
    (hQ₂ : Convex ℝ Q₂) (uμ₂ : Q₁ → Q₂) (V : Q₂ → Q₂)
    (xBar : Q₁) (uBar : Q₂) (τ : ℝ)
    (hτ : τ ∈ Set.Icc (0 : ℝ) 1)
    (hV : IsAdjointGradientMappingOn Q₂ φ Lphi V) :
    IsMaxOn
      (adjointGradientMaximand φ Lphi
        (predictedDualPoint hQ₂ uμ₂ xBar uBar τ hτ : E₂))
      Q₂
      (updatedDualPoint hQ₂ uμ₂ V xBar uBar τ hτ : E₂) := by
  -- `updatedDualPoint` is exactly the adjoint-gradient map `V` applied at the predicted point.
  simpa [updatedDualPoint_val] using
    isAdjointGradientMappingOn_isMaxOn hV
      (predictedDualPoint hQ₂ uμ₂ xBar uBar τ hτ)

/-- Helper for Theorem 6.2.3: evaluating the zero-smoothed dual objective at a selected primal
argmin replaces the infimum by the attained slice value. -/
theorem zeroSmoothedDualObjective_value_at_selector
    (problem : ImplementablePrimalDualStructure E₁ E₂)
    (x₀ : problem.dualSet → problem.primalSet)
    (hx₀ :
      ∀ u : problem.dualSet,
        (x₀ u : E₁) ∈
          argmin[problem.primalSet]
            (smoothedDualObjectiveMinimand problem.linearMap problem.smoothPart
              (fun _ : E₁ ↦ 0) 0 u))
    (u : problem.dualSet) :
    extendedRealRealPart
        (smoothedDualObjective problem.linearMap problem.primalSet
          problem.smoothPart problem.dualPenalty (fun _ : E₁ ↦ 0) 0) u =
      -problem.dualPenalty u +
        problem.linearMap (x₀ u) (u : E₂) +
        problem.smoothPart (x₀ u) := by
  -- The selected primal point `x₀ u` attains the zero-smoothed dual slice at `u`.
  have hvalue :
      extendedRealRealPart
          (smoothedDualObjective problem.linearMap problem.primalSet
            problem.smoothPart problem.dualPenalty (fun _ : E₁ ↦ 0) 0) u =
        -problem.dualPenalty u +
          problem.linearMap (x₀ u) (u : E₂) +
          problem.smoothPart (x₀ u) := by
    simpa using
      (smoothedDualObjective_value_at_selected_argmin problem.linearMap (hx₀ u))
  exact hvalue

/-- Helper for Theorem 6.2.3: a within-set gradient field with Lipschitz constant `L` yields the
standard lower quadratic model on a convex feasible set. -/
theorem lowerQuadraticModel_of_hasGradientWithinAt_lipschitzOn
    {Q : Set E₂} {φ : E₂ → ℝ} {g : E₂ → E₂} {L : NNReal}
    (hgrad : ∀ ⦃u : E₂⦄, u ∈ Q → HasGradientWithinAt φ (g u) Q u)
    (hg_lipschitz : LipschitzOnWith L g Q)
    (hQ_convex : Convex ℝ Q)
    {u₀ u : E₂} (hu₀ : u₀ ∈ Q) (hu : u ∈ Q) :
    φ u₀ +
        inner ℝ (g u₀) (u - u₀) -
        ((L : ℝ) / 2) * ‖u - u₀‖ ^ (2 : ℕ) ≤
      φ u := by
  have hgrad_neg :
      ∀ ⦃v : E₂⦄, v ∈ Q →
        HasGradientWithinAt (fun w : E₂ ↦ -φ w) (-g v) Q v := by
    intro v hv
    -- Negating the objective negates its within-set gradient witness.
    simpa using! ((hgrad hv).hasFDerivWithinAt.neg).hasGradientWithinAt
  have hg_neg_lipschitz : LipschitzOnWith L (fun v : E₂ ↦ -g v) Q := by
    intro v hv w hw
    -- The negated vector field has the same Lipschitz constant.
    simpa using hg_lipschitz hv hw
  have hupper_neg :
      -φ u ≤
        -φ u₀ +
          inner ℝ (-g u₀) (u - u₀) +
            ((L : ℝ) / 2) * ‖u - u₀‖ ^ (2 : ℕ) := by
    -- Apply the standard upper model to the negated objective.
    simpa using
      (upper_model_of_hasGradientWithinAt_lipschitzOn
        hgrad_neg hg_neg_lipschitz hQ_convex hu₀ hu)
  -- Rearranging the upper model for `-φ` gives the lower model for `φ`.
  simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm, inner_neg_left] using
    (neg_le_neg hupper_neg)

/-- Helper for Theorem 6.2.3: the chapter dual oracle attains the old smoothed primal value at
`xBar`. -/
theorem dualOracleValue_eq_oldSmoothedPrimalObjective
    (problem : ImplementablePrimalDualStructure E₁ E₂)
    {xBar : problem.primalSet} {μ₂ : {μ : ℝ // 0 < μ}} :
    smoothedPrimalObjective problem.linearMap problem.dualSet
        problem.smoothPart problem.dualPenalty problem.dualProxFunction (μ₂ : ℝ) xBar =
      problem.smoothPart xBar +
        problem.linearMap xBar (problem.dualOracleSolver xBar μ₂) -
        problem.dualPenalty (problem.dualOracleSolver xBar μ₂) -
        (μ₂ : ℝ) * problem.dualProxFunction (problem.dualOracleSolver xBar μ₂) := by
  -- Rewrite the supremum term by the oracle value supplied by the Chapter 6 argmax owner.
  have horacle :
      smoothedPrimalObjective problem.linearMap problem.dualSet
          (fun _ : E₁ ↦ 0) problem.dualPenalty problem.dualProxFunction (μ₂ : ℝ) xBar =
        smoothedPrimalObjectiveMaximand problem.linearMap
          problem.dualPenalty problem.dualProxFunction (μ₂ : ℝ) xBar
          (problem.dualOracleSolver xBar μ₂) := by
    exact smoothedPrimalObjectiveArgmax.value_eq (problem.dualOracleSolver_spec xBar μ₂)
  have hsSup :
      sSup
          (smoothedPrimalObjectiveMaximand problem.linearMap
            problem.dualPenalty problem.dualProxFunction (μ₂ : ℝ) (xBar : E₁) ''
            problem.dualSet) =
        smoothedPrimalObjectiveMaximand problem.linearMap
          problem.dualPenalty problem.dualProxFunction (μ₂ : ℝ) xBar
          (problem.dualOracleSolver xBar μ₂) := by
    simpa [smoothedPrimalObjective_apply] using horacle
  -- Expand the old smoothed primal objective after replacing the attained supremum.
  rw [smoothedPrimalObjective_apply, hsSup]
  simp [smoothedPrimalObjectiveMaximand, sub_eq_add_neg, add_left_comm, add_comm]

/-- Helper for Theorem 6.2.3: if `0 < μ₂` and `τ < 1`, then the updated smoothing
`μ₂⁺ = (1 - τ) μ₂` is still positive. -/
theorem reducedDualSmoothing_pos
    {μ₂ τ : ℝ} (hμ₂ : 0 < μ₂) (hτ_lt : τ < 1) :
    0 < reducedDualSmoothing μ₂ τ := by
  -- Positivity is preserved because both factors in `(1 - τ) μ₂` are positive.
  have hfactor : 0 < 1 - τ := sub_pos.mpr hτ_lt
  rw [reducedDualSmoothing_def]
  nlinarith

/-- Helper for Theorem 6.2.3: the selected zero-smoothed slice at the predicted point `\hat u`
is controlled by the affine linearization of the dual objective at `\hat u`. -/
theorem selectedAffineModel_le_explicitDualLinearization
    (problem : ImplementablePrimalDualStructure E₁ E₂)
    (x₀ : problem.dualSet → problem.primalSet)
    {u v : problem.dualSet}
    (hx₀ :
      ∀ u : problem.dualSet,
        (x₀ u : E₁) ∈
          argmin[problem.primalSet]
            (smoothedDualObjectiveMinimand problem.linearMap problem.smoothPart
              (fun _ : E₁ ↦ 0) 0 u)) :
    problem.smoothPart (x₀ u) +
        problem.linearMap (x₀ u) (v : E₂) -
        problem.dualPenalty v ≤
      extendedRealRealPart
          (smoothedDualObjective problem.linearMap problem.primalSet
            problem.smoothPart problem.dualPenalty (fun _ : E₁ ↦ 0) 0) u +
        inner ℝ
          ((InnerProductSpace.toDual ℝ E₂).symm (problem.linearMap (x₀ u)) -
            gradientWithin problem.dualPenalty problem.dualSet (u : E₂))
          ((v : E₂) - (u : E₂)) := by
  have hpenalty :
      problem.dualPenalty (u : E₂) +
          inner ℝ
            (gradientWithin problem.dualPenalty problem.dualSet (u : E₂))
            ((v : E₂) - (u : E₂)) ≤
        problem.dualPenalty v := by
    -- Convexity of the dual penalty gives the supporting nesterovHyperplane inequality at the base point.
    exact
      problem.dualPenalty_convex.lower_tangent_plane_of_hasGradientWithinAt
        (u : E₂)
        u.property
        (gradientWithin problem.dualPenalty problem.dualSet (u : E₂))
        (problem.dualPenalty_hasGradientWithinAt u.property)
        (v : E₂)
        v.property
  have hlinear :
      inner ℝ
          ((InnerProductSpace.toDual ℝ E₂).symm (problem.linearMap (x₀ u)))
          ((v : E₂) - (u : E₂)) =
        problem.linearMap (x₀ u) (v : E₂) - problem.linearMap (x₀ u) (u : E₂) := by
    -- The Riesz-vector form of `A (x₀ u)` evaluates to the expected affine increment.
    rw [InnerProductSpace.toDual_symm_apply]
    simp [map_sub]
  -- Expand the selected zero-smoothed dual value at `u`, then reduce the claim to the dual
  -- penalty tangent inequality.
  rw [zeroSmoothedDualObjective_value_at_selector problem x₀ hx₀ u]
  rw [inner_sub_left, hlinear]
  nlinarith

/-- Helper for Theorem 6.2.3: the old dual oracle dominates every feasible competitor in the
`oldSupport` owner, with the strong-convexity gain written directly at that competitor. -/
theorem oldSupportAtCompetitor_le_oldOracleSupport_sub_quadratic
    (problem : ImplementablePrimalDualStructure E₁ E₂)
    (hdualProx : StrongConvexOn problem.dualSet 1 problem.dualProxFunction)
    {xBar : problem.primalSet} {μ₂ : {μ : ℝ // 0 < μ}}
    (v : problem.dualSet) :
    let uMuBar := problem.dualOracleSolver xBar μ₂
    let oldSupport : E₂ → ℝ := fun w ↦
      problem.linearMap xBar w - problem.dualPenalty w - (μ₂ : ℝ) * problem.dualProxFunction w
    oldSupport (v : E₂) ≤
      oldSupport (uMuBar : E₂) -
        ((μ₂ : ℝ) / 2) * ‖(uMuBar : E₂) - (v : E₂)‖ ^ (2 : ℕ) := by
  let uMuBar := problem.dualOracleSolver xBar μ₂
  let oldSupport : E₂ → ℝ := fun w ↦
    problem.linearMap xBar w - problem.dualPenalty w - (μ₂ : ℝ) * problem.dualProxFunction w
  let oldSlice : E₂ → ℝ := fun w ↦
    problem.dualPenalty w + (μ₂ : ℝ) * problem.dualProxFunction w - problem.linearMap xBar w
  have huMu_mem : (uMuBar : E₂) ∈ problem.dualSet := uMuBar.property
  have huMu_min : IsMinOn oldSlice problem.dualSet (uMuBar : E₂) := by
    refine isMinOn_iff.mpr ?_
    intro w hw
    have hmax :
        smoothedPrimalObjectiveMaximand problem.linearMap problem.dualPenalty
            problem.dualProxFunction (μ₂ : ℝ) xBar w ≤
          smoothedPrimalObjectiveMaximand problem.linearMap problem.dualPenalty
            problem.dualProxFunction (μ₂ : ℝ) xBar (uMuBar : E₂) := by
      exact (isMaxOn_iff.mp (problem.dualOracleSolver_isMaxOn xBar μ₂)) w hw
    have hu_neg :
        oldSlice (uMuBar : E₂) =
          -smoothedPrimalObjectiveMaximand problem.linearMap problem.dualPenalty
            problem.dualProxFunction (μ₂ : ℝ) xBar (uMuBar : E₂) := by
      simp [oldSlice, smoothedPrimalObjectiveMaximand, sub_eq_add_neg]
      ring
    have hw_neg :
        oldSlice w =
          -smoothedPrimalObjectiveMaximand problem.linearMap problem.dualPenalty
            problem.dualProxFunction (μ₂ : ℝ) xBar w := by
      simp [oldSlice, smoothedPrimalObjectiveMaximand, sub_eq_add_neg]
      ring
    rw [hu_neg, hw_neg]
    exact neg_le_neg hmax
  have hold_strong :
      StrongConvexOn problem.dualSet (μ₂ : ℝ) oldSlice := by
    -- Rewrite the Chapter 6 slice strong-convexity owner to the old slice used by the update.
    simpa [oldSlice] using
      (smoothedObjective_slice_strongConvexOn
        problem.linearMap
        problem.dualSet
        problem.dualPenalty
        problem.dualProxFunction
        problem.dualPenalty_convex
        hdualProx
        μ₂.property
        (xBar : E₁))
  have hquad :
      oldSlice (v : E₂) ≥
        oldSlice (uMuBar : E₂) +
          ((μ₂ : ℝ) / 2) * ‖(v : E₂) - (uMuBar : E₂)‖ ^ (2 : ℕ) := by
    -- Compare the old oracle with the arbitrary feasible competitor `v`.
    exact hold_strong.quadratic_growth_of_isMinOn_of_mem
      huMu_mem
      huMu_min
      (v : E₂)
      v.property
  have hquad' :
      -(oldSupport (v : E₂)) ≥
        -(oldSupport (uMuBar : E₂)) +
          ((μ₂ : ℝ) / 2) * ‖(v : E₂) - (uMuBar : E₂)‖ ^ (2 : ℕ) := by
    -- Rewrite the old-slice inequality into the negated `oldSupport` normal form first.
    simpa [oldSlice, oldSupport, sub_eq_add_neg, add_assoc, add_left_comm, add_comm]
      using hquad
  have hquad'' :
      -(oldSupport (v : E₂)) ≥
        -(oldSupport (uMuBar : E₂)) +
          ((μ₂ : ℝ) / 2) * ‖(uMuBar : E₂) - (v : E₂)‖ ^ (2 : ℕ) := by
    -- Normalize the distance so the support statement uses the oracle-minus-competitor order.
    simpa [norm_sub_rev] using hquad'
  -- Negating the old slice again converts the quadratic growth statement into the support owner.
  nlinarith [hquad'']

/-- Helper for Theorem 6.2.3: once the quadratic model is evaluated at the actual adjoint-gradient
update `\bar u_+ = V(\hat u)`, the lower smooth model of `φ` at `\hat u` upgrades it to the true
dual value `φ(\bar u_+)`. -/
theorem predictedDualModel_le_updatedDualValue
    (problem : ImplementablePrimalDualStructure E₁ E₂)
    (V : problem.dualSet → problem.dualSet)
    (Lphi : NNReal)
    {xBar : problem.primalSet} {uBar : problem.dualSet} {μ₂ : {μ : ℝ // 0 < μ}} {τ : ℝ}
    (hτ : 0 < τ) (hτ_lt : τ < 1)
    (hphi_hasGradientWithinAt :
      ∀ ⦃u : E₂⦄, u ∈ problem.dualSet →
        HasGradientWithinAt
          (fun u : E₂ ↦
            extendedRealRealPart
              (smoothedDualObjective problem.linearMap problem.primalSet
                problem.smoothPart problem.dualPenalty (fun _ : E₁ ↦ 0) 0) u)
          (gradient
            (fun u : E₂ ↦
              extendedRealRealPart
                (smoothedDualObjective problem.linearMap problem.primalSet
                  problem.smoothPart problem.dualPenalty (fun _ : E₁ ↦ 0) 0) u)
            u)
          problem.dualSet
          u)
    (hphi_lipschitz :
      LipschitzOnWith Lphi
        (gradient
          (fun u : E₂ ↦
            extendedRealRealPart
              (smoothedDualObjective problem.linearMap problem.primalSet
                problem.smoothPart problem.dualPenalty (fun _ : E₁ ↦ 0) 0) u))
        problem.dualSet) :
    let φ : E₂ → ℝ := fun u : E₂ ↦
      extendedRealRealPart
        (smoothedDualObjective problem.linearMap problem.primalSet
          problem.smoothPart problem.dualPenalty (fun _ : E₁ ↦ 0) 0) u
    let hτIcc := tau_mem_Icc hτ hτ_lt
    let uHat :=
      predictedDualPoint problem.dualSet_convex
        (fun x : problem.primalSet ↦ problem.dualOracleSolver x μ₂) xBar uBar τ hτIcc
    let uBarPlus :=
      updatedDualPoint problem.dualSet_convex
        (fun x : problem.primalSet ↦ problem.dualOracleSolver x μ₂) V xBar uBar τ hτIcc
    φ uHat +
        adjointGradientMaximand φ (Lphi : ℝ) (uHat : E₂) (uBarPlus : E₂) ≤
      φ uBarPlus := by
  let φ : E₂ → ℝ := fun u : E₂ ↦
    extendedRealRealPart
      (smoothedDualObjective problem.linearMap problem.primalSet
        problem.smoothPart problem.dualPenalty (fun _ : E₁ ↦ 0) 0) u
  let hτIcc := tau_mem_Icc hτ hτ_lt
  let uHat :=
    predictedDualPoint problem.dualSet_convex
      (fun x : problem.primalSet ↦ problem.dualOracleSolver x μ₂) xBar uBar τ hτIcc
  let uBarPlus :=
    updatedDualPoint problem.dualSet_convex
      (fun x : problem.primalSet ↦ problem.dualOracleSolver x μ₂) V xBar uBar τ hτIcc
  have hlower :=
    (lowerQuadraticModel_of_hasGradientWithinAt_lipschitzOn
      hphi_hasGradientWithinAt
      hphi_lipschitz
      problem.dualSet_convex
      uHat.property
      uBarPlus.property)
  -- Rewrite the lower quadratic model exactly in the `adjointGradientMaximand` normal form.
  change
    φ uHat +
        (inner ℝ (gradient φ (uHat : E₂)) ((uBarPlus : E₂) - (uHat : E₂)) -
          ((Lphi : ℝ) / 2) * ‖(uBarPlus : E₂) - (uHat : E₂)‖ ^ (2 : ℕ)) ≤
      φ uBarPlus
  nlinarith [hlower]

private theorem weighted_excessive_bound
    {τ a b c r m n g₁ g₂ : ℝ} (hτ : 0 < τ) (ht : τ < 1)
    (hp : a ≤ (1-τ)*b + τ*c)
    (hb : b ≤ m + g₁ - r)
    (hc : c ≤ m + g₂)
    (hg : (1-τ)*g₁ + τ*g₂ = n) :
    a ≤ m + n - (1-τ)*r := by
  have hi := mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr ht.le)
  have hj := mul_le_mul_of_nonneg_left hc hτ.le
  linarith only [hp, hi, hj, hg]

private theorem step_quadratic_bound {τ μ L : ℝ}
    (hτ : 0 < τ) (ht : τ < 1) (hμ : 0 < μ) (hL : 0 ≤ L)
    (hstep : τ^2 / (1-τ) ≤ μ/L) (d : E₂) :
    L / 2 * ‖τ • d‖^2 ≤ (1-τ) * (μ / 2 * ‖d‖^2) := by
  have h : L * τ^2 ≤ μ * (1-τ) := by
    rcases hL.eq_or_lt with h|h
    · rw [← h, zero_mul]
      exact mul_nonneg hμ.le (sub_nonneg.mpr ht.le)
    · nlinarith only [(div_le_div_iff₀ (sub_pos.mpr ht) h).mp hstep]
  rw [norm_smul, Real.norm_of_nonneg hτ.le, mul_pow]
  linarith only [mul_le_mul_of_nonneg_right h (sq_nonneg ‖d‖)]

set_option maxHeartbeats 1000000 in
/-- Theorem 6.2.3: in the chapter's implementable primal-dual setting, let `(\bar x, \bar u)`
satisfy the excessive-gap condition with `μ₁ = 0`, let `x₀` select the zero-smoothing primal
minimizer at every feasible dual point, and let `V` be the chapter adjoint-gradient update map
for the actual zero-smoothed dual objective `φ`, whose gradient exists on the feasible dual set
and is Lipschitz there with constant `L₂(φ)`. Assume in addition that the chosen selector `x₀`
is the Chapter 6 zero-smoothed minimizer selection identified by the dual-gradient formula
`∇φ(u) = A x₀(u) - ∇ \hat φ(u)` on the feasible dual set, and that the chapter dual prox function
is `1`-strongly convex on the feasible dual set. Set
`\hat u = (1 - τ) \bar u + τ u_{μ₂}(\bar x)`,
`\bar x_+ = (1 - τ) \bar x + τ x₀(\hat u)`, and
`\bar u_+ = V(\hat u)`.
If `τ ∈ (0, 1)` satisfies
`τ^2 / (1 - τ) ≤ μ₂ / L₂(φ)`, then the updated pair `(\bar x_+, \bar u_+)` again satisfies the
excessive-gap condition with `μ₁ = 0` and smoothing parameter `μ₂⁺ = (1 - τ) μ₂`. -/
theorem excessive_gap_condition_preserved
    (problem : ImplementablePrimalDualStructure E₁ E₂)
    (hdualProx : StrongConvexOn problem.dualSet 1 problem.dualProxFunction)
    (x₀ : problem.dualSet → problem.primalSet) (V : problem.dualSet → problem.dualSet)
    (Lphi : NNReal)
    {xBar : problem.primalSet} {uBar : problem.dualSet} {μ₂ : {μ : ℝ // 0 < μ}} {τ : ℝ}
    (hgap :
      satisfiesExcessiveGapConditionWithMu1Zero
        (fun x : problem.primalSet ↦
          smoothedPrimalObjective problem.linearMap problem.dualSet
            problem.smoothPart problem.dualPenalty problem.dualProxFunction (μ₂ : ℝ) x)
        (fun u : problem.dualSet ↦
          extendedRealRealPart
            (smoothedDualObjective problem.linearMap problem.primalSet
              problem.smoothPart problem.dualPenalty (fun _ : E₁ ↦ 0) 0) u)
        xBar
        uBar)
    (hx₀ :
      ∀ u : problem.dualSet,
        (x₀ u : E₁) ∈
          argmin[problem.primalSet]
            (smoothedDualObjectiveMinimand problem.linearMap problem.smoothPart
              (fun _ : E₁ ↦ 0) 0 u))
    (hphi_hasGradientWithinAt :
      ∀ ⦃u : E₂⦄, u ∈ problem.dualSet →
        HasGradientWithinAt
          (fun u : E₂ ↦
            extendedRealRealPart
              (smoothedDualObjective problem.linearMap problem.primalSet
                problem.smoothPart problem.dualPenalty (fun _ : E₁ ↦ 0) 0) u)
          (gradient
            (fun u : E₂ ↦
              extendedRealRealPart
                (smoothedDualObjective problem.linearMap problem.primalSet
                  problem.smoothPart problem.dualPenalty (fun _ : E₁ ↦ 0) 0) u)
            u)
          problem.dualSet
          u)
    (hphi_lipschitz :
      LipschitzOnWith Lphi
          (gradient
            (fun u : E₂ ↦
              extendedRealRealPart
                (smoothedDualObjective problem.linearMap problem.primalSet
                  problem.smoothPart problem.dualPenalty (fun _ : E₁ ↦ 0) 0) u))
        problem.dualSet)
    (hgradient_eq_selectedSlope :
      ∀ u : problem.dualSet,
        gradient
            (fun u : E₂ ↦
              extendedRealRealPart
                (smoothedDualObjective problem.linearMap problem.primalSet
                  problem.smoothPart problem.dualPenalty (fun _ : E₁ ↦ 0) 0) u)
            (u : E₂) =
          (InnerProductSpace.toDual ℝ E₂).symm (problem.linearMap (x₀ u)) -
            gradientWithin problem.dualPenalty problem.dualSet (u : E₂))
    (hτ : 0 < τ) (hτ_lt : τ < 1)
    (hstep :
      τ ^ (2 : ℕ) / (1 - τ) ≤
        (μ₂ : ℝ) / (Lphi : ℝ))
    (hV :
      IsAdjointGradientMappingOn
        problem.dualSet
        (fun u : E₂ ↦
          extendedRealRealPart
            (smoothedDualObjective problem.linearMap problem.primalSet
              problem.smoothPart problem.dualPenalty (fun _ : E₁ ↦ 0) 0) u)
        (Lphi : ℝ)
        V) :
    satisfiesExcessiveGapConditionWithMu1Zero
      (fun x : problem.primalSet ↦
        smoothedPrimalObjective problem.linearMap problem.dualSet
          problem.smoothPart problem.dualPenalty problem.dualProxFunction
          (reducedDualSmoothing μ₂ τ) x)
      (fun u : problem.dualSet ↦
        extendedRealRealPart
          (smoothedDualObjective problem.linearMap problem.primalSet
            problem.smoothPart problem.dualPenalty (fun _ : E₁ ↦ 0) 0) u)
      (updatedPrimalPoint problem.primalSet_convex problem.dualSet_convex x₀
        (fun x : problem.primalSet ↦ problem.dualOracleSolver x μ₂) xBar uBar τ
        (tau_mem_Icc hτ hτ_lt))
      (updatedDualPoint problem.dualSet_convex
        (fun x : problem.primalSet ↦ problem.dualOracleSolver x μ₂) V xBar uBar τ
        (tau_mem_Icc hτ hτ_lt)) := by
  let φ : E₂ → ℝ := fun u : E₂ ↦
    extendedRealRealPart
      (smoothedDualObjective problem.linearMap problem.primalSet
        problem.smoothPart problem.dualPenalty (fun _ : E₁ ↦ 0) 0) u
  let hτIcc := tau_mem_Icc hτ hτ_lt
  let uHat :=
    predictedDualPoint problem.dualSet_convex
      (fun x : problem.primalSet ↦ problem.dualOracleSolver x μ₂) xBar uBar τ hτIcc
  let xBarPlus :=
    updatedPrimalPoint problem.primalSet_convex problem.dualSet_convex x₀
      (fun x : problem.primalSet ↦ problem.dualOracleSolver x μ₂) xBar uBar τ hτIcc
  let μ₂Plus : {μ : ℝ // 0 < μ} :=
    ⟨reducedDualSmoothing μ₂ τ, reducedDualSmoothing_pos μ₂.property hτ_lt⟩
  let uPlusOracle := problem.dualOracleSolver xBarPlus μ₂Plus
  let uBarPlus :=
    updatedDualPoint problem.dualSet_convex
      (fun x : problem.primalSet ↦ problem.dualOracleSolver x μ₂) V xBar uBar τ hτIcc
  let u₂ := problem.dualOracleSolver xBar μ₂
  let g := gradient φ (uHat : E₂)
  let S := fun u : problem.dualSet => problem.smoothPart (x₀ uHat) +
    problem.linearMap (x₀ uHat) (u : E₂) - problem.dualPenalty u
  let P := fun u : problem.dualSet => problem.smoothPart xBar +
    problem.linearMap xBar (u : E₂) - problem.dualPenalty u -
    (μ₂ : ℝ) * problem.dualProxFunction u
  let F := smoothedPrimalObjective problem.linearMap problem.dualSet
    problem.smoothPart problem.dualPenalty problem.dualProxFunction
  have hS (u : problem.dualSet) : S u ≤ φ uHat + inner ℝ g ((u : E₂) - uHat) := by
    have h := selectedAffineModel_le_explicitDualLinearization problem x₀
      (u := uHat) (v := u) hx₀
    rw [← hgradient_eq_selectedSlope] at h
    exact h
  have hφB : φ uBar ≤ S uBar := by
    have hi := (isMinOn_iff.mp (hx₀ uBar).2) _ (x₀ uHat).property
    simp only [smoothedDualObjectiveMinimand, zero_mul, add_zero] at hi
    unfold φ S
    rw [zeroSmoothedDualObjective_value_at_selector problem x₀ hx₀ uBar]
    linarith only [hi]
  have hold : P u₂ ≤ φ uBar := by
    have h : F (μ₂ : ℝ) xBar ≤ φ uBar := hgap
    unfold F at h
    rw [dualOracleValue_eq_oldSmoothedPrimalObjective problem] at h
    exact h
  let r := (μ₂ : ℝ) / 2 * ‖(uPlusOracle : E₂) - u₂‖^2
  have hP : P uPlusOracle ≤ φ uHat + inner ℝ g ((uBar : E₂) - uHat) - r := by
    have h := oldSupportAtCompetitor_le_oldOracleSupport_sub_quadratic problem hdualProx
      (xBar := xBar) (μ₂ := μ₂) uPlusOracle
    dsimp only at h
    have hb := hold.trans (hφB.trans (hS uBar))
    dsimp only [P,u₂,r] at hb ⊢
    rw [norm_sub_rev]
    linarith only [h,hb]
  have hone_sub_nonneg : 0 ≤ 1 - τ := sub_nonneg.mpr hτ_lt.le
  have hsmooth_conv :
      problem.smoothPart xBarPlus ≤
        (1 - τ) * problem.smoothPart xBar + τ * problem.smoothPart (x₀ uHat) := by
    -- Convexity of `\hat f` controls the updated primal point by its two defining endpoints.
    simpa [xBarPlus, uHat, hτIcc, updatedPrimalPoint_val] using
      (problem.smoothPart_convex.2 xBar.property (x₀ uHat).property hone_sub_nonneg hτ.le
        (by ring))
  have hxBarPlus_val :
      (xBarPlus : E₁) = (1 - τ) • (xBar : E₁) + τ • (x₀ uHat : E₁) := by
    simp [xBarPlus, uHat, updatedPrimalPoint_val]
  have hnew_value :
      smoothedPrimalObjective problem.linearMap problem.dualSet
          problem.smoothPart problem.dualPenalty problem.dualProxFunction
          (reducedDualSmoothing μ₂ τ) xBarPlus =
        problem.smoothPart xBarPlus +
          problem.linearMap xBarPlus (uPlusOracle : E₂) -
          problem.dualPenalty uPlusOracle -
          (reducedDualSmoothing μ₂ τ) * problem.dualProxFunction uPlusOracle := by
    have horacle_new :
        smoothedPrimalObjective problem.linearMap problem.dualSet
            problem.smoothPart problem.dualPenalty problem.dualProxFunction (μ₂Plus : ℝ) xBarPlus =
          problem.smoothPart xBarPlus +
            problem.linearMap xBarPlus (problem.dualOracleSolver xBarPlus μ₂Plus : E₂) -
            problem.dualPenalty (problem.dualOracleSolver xBarPlus μ₂Plus) -
            (μ₂Plus : ℝ) * problem.dualProxFunction (problem.dualOracleSolver xBarPlus μ₂Plus) := by
      exact dualOracleValue_eq_oldSmoothedPrimalObjective problem
    -- Evaluate the new smoothed primal objective at the actual new oracle.
    simpa [μ₂Plus, uPlusOracle] using horacle_new
  have hlinear_split :
      problem.linearMap xBarPlus (uPlusOracle : E₂) =
        (1 - τ) * problem.linearMap xBar (uPlusOracle : E₂) +
          τ * problem.linearMap (x₀ uHat) (uPlusOracle : E₂) := by
    -- The linear map in the primal variable splits exactly across the update formula.
    rw [hxBarPlus_val]
    simp
  have hsplit : F (reducedDualSmoothing μ₂ τ) xBarPlus ≤
      (1-τ) * P uPlusOracle + τ * S uPlusOracle := by
    unfold F P S
    rw [hnew_value, hlinear_split, reducedDualSmoothing_def]
    linarith only [hsmooth_conv]
  -- The model competitor is the interpolation of uBar with the new oracle.
  -- It is essential to keep this interpolation inside the dual set.
  let v : E₂ := (1-τ) • (uBar : E₂) + τ • (uPlusOracle : E₂)
  have hv : v ∈ problem.dualSet :=
    problem.dualSet_convex uBar.property uPlusOracle.property hone_sub_nonneg hτ.le (by ring)
  have hlin : (1-τ) * inner ℝ g ((uBar : E₂) - uHat) +
      τ * inner ℝ g ((uPlusOracle : E₂) - uHat) = inner ℝ g (v - uHat) := by
    simp only [v, inner_sub_right, inner_add_right, real_inner_smul_right]
    ring
  have hsum := weighted_excessive_bound hτ hτ_lt hsplit hP (hS uPlusOracle) hlin
  have he : v - (uHat : E₂) = τ • ((uPlusOracle : E₂) - u₂) := by
    dsimp only [v, uHat, predictedDualPoint_val, u₂]
    module
  have hquad : (Lphi : ℝ) / 2 * ‖v - (uHat : E₂)‖^2 ≤ (1-τ) * r := by
    rw [he]
    exact step_quadratic_bound hτ hτ_lt μ₂.property Lphi.property hstep _
  have hmax : adjointGradientMaximand φ Lphi uHat v ≤
      adjointGradientMaximand φ Lphi uHat uBarPlus :=
    updatedDualPoint_isMaxOn problem.dualSet_convex
      (fun x : problem.primalSet => problem.dualOracleSolver x μ₂) V xBar uBar τ hτIcc hV hv
  have hdual : φ uHat + adjointGradientMaximand φ Lphi uHat uBarPlus ≤ φ uBarPlus :=
    predictedDualModel_le_updatedDualValue problem V Lphi hτ hτ_lt
      hphi_hasGradientWithinAt hphi_lipschitz
  change F (reducedDualSmoothing μ₂ τ) xBarPlus ≤ φ uBarPlus
  refine le_trans ?_ ((add_le_add le_rfl hmax).trans hdual)
  change _ ≤ φ uHat + (inner ℝ g (v - uHat) - (Lphi : ℝ)/2 * ‖v - (uHat : E₂)‖^2)
  linarith only [hsum,hquad]

end Theorem

end StronglyConvexDualUpdate
