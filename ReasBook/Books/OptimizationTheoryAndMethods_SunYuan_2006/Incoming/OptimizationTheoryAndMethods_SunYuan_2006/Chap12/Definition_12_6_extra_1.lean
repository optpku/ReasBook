/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import Incoming.OptimizationTheoryAndMethods_SunYuan_2006.Compat
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Order.Filter.AtTopBot.Basic
import SunYuanOptimizationTheoryMethods.Chapter12.Assumption_12_3_2
import ReasLib.Optimization.EqualityConstrained.SecondOrderCorrection

open Asymptotics Filter

-- The source-facing 12.6 correction-step surface is expressed with the chapter's canonical SQP
-- subproblem owners from `Assumption_12_3_2`, while the asymptotic pieces use the canonical
-- mathlib owners `Asymptotics.IsBigO` and `Filter.Eventually`.

/- OptimizationTheoryAndMethods_SunYuan_2006:Chap12/Definition_12_6_extra_1.lean
Chapter 12, Definition 12.6-extra-1. With penalty `Pσ`, iterates `x_k`, SQP steps `d_k`
and corrections `dHat_k`, the correction criterion couples the quadratic size estimate
`‖dHat_k‖ = O(‖d_k‖^2)` with eventual strict penalty decrease at `x_k + d_k + dHat_k`
in (12.6.1) and (12.6.2).
-/
#check (_root_.IsSecondOrderCorrectionStep :
  ∀ {Point : Type*} [NormedAddCommGroup Point],
    (Point → ℝ) → (ℕ → Point) → (ℕ → Point) → (ℕ → Point) → Prop)

#check (_root_.IsSecondOrderCorrectionStep.isBigO :
  ∀ {Point : Type*} [NormedAddCommGroup Point]
    {Pσ : Point → ℝ} {x d dHat : ℕ → Point},
    IsSecondOrderCorrectionStep Pσ x d dHat →
    IsBigO atTop (fun k ↦ ‖dHat k‖) (fun k ↦ ‖d k‖ ^ (2 : ℕ)))

#check (_root_.IsSecondOrderCorrectionStep.penaltyDecrease :
  ∀ {Point : Type*} [NormedAddCommGroup Point]
    {Pσ : Point → ℝ} {x d dHat : ℕ → Point},
    IsSecondOrderCorrectionStep Pσ x d dHat →
    ∀ᶠ k in atTop, Pσ (x k + d k + dHat k) < Pσ (x k))

#check (_root_.isSecondOrderCorrectionStep_iff :
  ∀ {Point : Type*} [NormedAddCommGroup Point]
    (Pσ : Point → ℝ) (x d dHat : ℕ → Point),
    IsSecondOrderCorrectionStep Pσ x d dHat ↔
      IsBigO atTop (fun k ↦ ‖dHat k‖) (fun k ↦ ‖d k‖ ^ (2 : ℕ)) ∧
        ∀ᶠ k in atTop, Pσ (x k + d k + dHat k) < Pσ (x k))

#check (_root_.isSecondOrderCorrectionStep_iff_exists_eventually :
  ∀ {Point : Type*} [NormedAddCommGroup Point]
    (Pσ : Point → ℝ) (x d dHat : ℕ → Point),
    IsSecondOrderCorrectionStep Pσ x d dHat ↔
      IsBigO atTop (fun k ↦ ‖dHat k‖) (fun k ↦ ‖d k‖ ^ (2 : ℕ)) ∧
        ∃ K : ℕ, ∀ k : ℕ, K ≤ k → Pσ (x k + d k + dHat k) < Pσ (x k))

/- The shifted quadratic model is (12.6.3). -/
#check (_root_.secondOrderCorrectionObjective :
  ∀ {Point : Type*} [NormedAddCommGroup Point] [InnerProductSpace ℝ Point],
    Point → Point → (Point →L[ℝ] Point) → Point → ℝ)

#check (_root_.secondOrderCorrectionObjective_eq :
  ∀ {Point : Type*} [NormedAddCommGroup Point] [InnerProductSpace ℝ Point]
    (gk dk : Point) (Bk : Point →L[ℝ] Point) (dHat : Point),
    secondOrderCorrectionObjective gk dk Bk dHat =
      inner ℝ gk (dk + dHat) +
        (1 / 2 : ℝ) * inner ℝ (dk + dHat) (Bk (dk + dHat)))

/- The correction subproblem minimizes (12.6.3) subject to the correction equation (12.6.4),
`A(x_k)ᵀ dHat_k = -c(x_k + d_k)`. -/
#check (_root_.IsSecondOrderCorrectionSubproblemSolution :
  ∀ {Point Multiplier : Type*}
    [NormedAddCommGroup Point] [InnerProductSpace ℝ Point] [CompleteSpace Point]
    [NormedAddCommGroup Multiplier] [InnerProductSpace ℝ Multiplier] [CompleteSpace Multiplier],
    Point → Point → (Point →L[ℝ] Point) → (Multiplier →L[ℝ] Point) → Multiplier → Point → Prop)

#check (_root_.isSecondOrderCorrectionSubproblemSolution_iff :
  ∀ {Point Multiplier : Type*}
    [NormedAddCommGroup Point] [InnerProductSpace ℝ Point] [CompleteSpace Point]
    [NormedAddCommGroup Multiplier] [InnerProductSpace ℝ Multiplier] [CompleteSpace Multiplier]
    (gk dk : Point) (Bk : Point →L[ℝ] Point)
    (Ak : Multiplier →L[ℝ] Point) (cNext : Multiplier) (dHat : Point),
    IsSecondOrderCorrectionSubproblemSolution gk dk Bk Ak cNext dHat ↔
      satisfiesSqpLinearizedConstraints Ak cNext dHat ∧
        ∀ d' : Point, satisfiesSqpLinearizedConstraints Ak cNext d' →
          secondOrderCorrectionObjective gk dk Bk dHat ≤
            secondOrderCorrectionObjective gk dk Bk d')

#check (_root_.IsSecondOrderCorrectionSubproblemSolution.feasible :
  ∀ {Point Multiplier : Type*}
    [NormedAddCommGroup Point] [InnerProductSpace ℝ Point] [CompleteSpace Point]
    [NormedAddCommGroup Multiplier] [InnerProductSpace ℝ Multiplier] [CompleteSpace Multiplier]
    {gk dk : Point} {Bk : Point →L[ℝ] Point}
    {Ak : Multiplier →L[ℝ] Point} {cNext : Multiplier} {dHat : Point},
    IsSecondOrderCorrectionSubproblemSolution gk dk Bk Ak cNext dHat →
    satisfiesSqpLinearizedConstraints Ak cNext dHat)

#check (_root_.IsSecondOrderCorrectionSubproblemSolution.objective_le :
  ∀ {Point Multiplier : Type*}
    [NormedAddCommGroup Point] [InnerProductSpace ℝ Point] [CompleteSpace Point]
    [NormedAddCommGroup Multiplier] [InnerProductSpace ℝ Multiplier] [CompleteSpace Multiplier]
    {gk dk : Point} {Bk : Point →L[ℝ] Point}
    {Ak : Multiplier →L[ℝ] Point} {cNext : Multiplier} {dHat : Point},
    IsSecondOrderCorrectionSubproblemSolution gk dk Bk Ak cNext dHat →
      ∀ d' : Point, satisfiesSqpLinearizedConstraints Ak cNext d' →
        secondOrderCorrectionObjective gk dk Bk dHat ≤
          secondOrderCorrectionObjective gk dk Bk d')

-- The book derives the multiplier equations only after extra convergence and second-order
-- hypotheses, so this file keeps `(12.6.6)`-`(12.6.9)` as an explicit predicate on the equations
-- themselves rather than as a stronger existence theorem.
#check (_root_.satisfiesSecondOrderCorrectionMultiplierEquations :
  ∀ {Point Multiplier : Type*}
    [NormedAddCommGroup Point] [InnerProductSpace ℝ Point] [CompleteSpace Point]
    [NormedAddCommGroup Multiplier] [InnerProductSpace ℝ Multiplier] [CompleteSpace Multiplier],
    Point → Point → Point → (Point →L[ℝ] Point) → (Multiplier →L[ℝ] Point) →
      Multiplier → Multiplier → Prop)

#check (_root_.satisfiesSecondOrderCorrectionMultiplierEquations_iff :
  ∀ {Point Multiplier : Type*}
    [NormedAddCommGroup Point] [InnerProductSpace ℝ Point] [CompleteSpace Point]
    [NormedAddCommGroup Multiplier] [InnerProductSpace ℝ Multiplier] [CompleteSpace Multiplier]
    (gk dk dHat : Point)
    (Bk : Point →L[ℝ] Point)
    (Ak : Multiplier →L[ℝ] Point)
    (ck cNext : Multiplier),
    satisfiesSecondOrderCorrectionMultiplierEquations gk dk dHat Bk Ak ck cNext ↔
      ∃ lam lamHat : Multiplier,
        Bk dk = -gk + Ak lam ∧
          Ak.adjoint dk = -ck ∧
          Bk dk + Bk dHat = -gk + Ak lamHat ∧
          Ak.adjoint dHat = -cNext)

#check (_root_.satisfiesSecondOrderCorrectionMultiplierEquations_baseFeasibility :
  ∀ {Point Multiplier : Type*}
    [NormedAddCommGroup Point] [InnerProductSpace ℝ Point] [CompleteSpace Point]
    [NormedAddCommGroup Multiplier] [InnerProductSpace ℝ Multiplier] [CompleteSpace Multiplier]
    (gk dk dHat : Point)
    (Bk : Point →L[ℝ] Point)
    (Ak : Multiplier →L[ℝ] Point)
    (ck cNext : Multiplier),
    satisfiesSecondOrderCorrectionMultiplierEquations gk dk dHat Bk Ak ck cNext →
    satisfiesSqpLinearizedConstraints Ak ck dk)

#check (_root_.satisfiesSecondOrderCorrectionMultiplierEquations_correctionFeasibility :
  ∀ {Point Multiplier : Type*}
    [NormedAddCommGroup Point] [InnerProductSpace ℝ Point] [CompleteSpace Point]
    [NormedAddCommGroup Multiplier] [InnerProductSpace ℝ Multiplier] [CompleteSpace Multiplier]
    (gk dk dHat : Point)
    (Bk : Point →L[ℝ] Point)
    (Ak : Multiplier →L[ℝ] Point)
    (ck cNext : Multiplier),
    satisfiesSecondOrderCorrectionMultiplierEquations gk dk dHat Bk Ak ck cNext →
    satisfiesSqpLinearizedConstraints Ak cNext dHat)

/- The feasibility equations (12.6.7) and (12.6.9) use the base residual `c(x_k)`
and the trial residual `c(x_k + d_k)`, respectively. Projecting the two stationarity
equations (12.6.6) and (12.6.8) gives the vanishing relation (12.6.10). -/
#check (_root_.projectedSecondOrderCorrection_eq_zero_of_multiplierEquations :
  ∀ {Point Multiplier : Type*}
    [NormedAddCommGroup Point] [InnerProductSpace ℝ Point] [CompleteSpace Point]
    [NormedAddCommGroup Multiplier] [InnerProductSpace ℝ Multiplier] [CompleteSpace Multiplier]
    (projector : Point →L[ℝ] Point)
    (gk dk dHat : Point)
    (Bk : Point →L[ℝ] Point)
    (Ak : Multiplier →L[ℝ] Point)
    (ck cNext : Multiplier),
    (∀ μ : Multiplier, projector (Ak μ) = 0) →
    satisfiesSecondOrderCorrectionMultiplierEquations gk dk dHat Bk Ak ck cNext →
    projector (Bk dHat) = 0)
