/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter12.Exercise_12_6
import Mathlib.Tactic.Recall

noncomputable section
section
local notation "Point" => EuclideanSpace ℝ (Fin 2)
local notation "PenaltyWeights" => EuclideanSpace ℝ (Fin 1)
local notation "Matrix2" => Matrix (Fin 2) (Fin 2) ℝ
open scoped StandardPenaltyProblem
local notation:max "P_" σ =>
  P_[maratosProblem.toStandardPenaltyProblem] (maratosPenaltyWeights σ)
local notation:max "SR_[" σ ", " β ", " iterate ", " hessianApprox "]" =>
  StandardPenaltyProblem.IsWatchdogSufficientReduction
    maratosProblem.toStandardPenaltyProblem
    (maratosPenaltyWeights σ)
    β
    iterate
    hessianApprox
    1
    1

-- S-085-L179
recall _root_.maratosWatchdogRunAt_watchdogOvercomesMaratosEffectAt {σ β ε : ℝ} (hσ : 0 < σ) (hε : 0 < ε)
    {method : WatchdogMethod 2}
    {hessianApprox : ℕ → Matrix2}
    (hRun : maratosWatchdogRunAt σ β ε method hessianApprox)
    (hSufficient : SR_[σ, β, method.iterate, hessianApprox]) :
    WatchdogOvercomesMaratosEffectAt σ ε method

-- S-085-L212
recall _root_.watchdogTechnique_overcomesMaratosEffect {σ β : ℝ} (hσ : 0 < σ) (hβ : β ∈ Set.Ioo (0 : ℝ) ((1 / 2 : ℝ))) :
    ∃ δ > 0, ∀ {ε : ℝ} (_hε : 0 < ε) (_hεδ : ε < δ),
      ∃ (method : WatchdogMethod 2) (hessianApprox : ℕ → Matrix2),
        maratosWatchdogRunAt σ β ε method hessianApprox ∧
          SR_[σ, β, method.iterate, hessianApprox] ∧
          WatchdogOvercomesMaratosEffectAt σ ε method

end
end
