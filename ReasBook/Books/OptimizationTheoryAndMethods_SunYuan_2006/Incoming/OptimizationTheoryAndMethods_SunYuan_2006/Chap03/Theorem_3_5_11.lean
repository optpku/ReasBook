/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter03.Theorem_3_5_11
import SunYuanOptimizationTheoryMethods.Chapter03.Theorem_3_5_10.Scaling
import SunYuanOptimizationTheoryMethods.Chapter03.Theorem_3_5_11.ScaledExample
import Mathlib.Tactic.Recall

-- The Wolfe inequalities alone allow bounded directions which leave
-- part of the gradient untouched. The version with scaled eigenvectors
-- replaces the unit-direction separation condition in the six statements below.
#check @SunYuan.WolfeExample.bounded_counterexample
#check @secondOrderStepRule_scaled_convergence
#check @SunYuan.WolfeWells.unit_counterexample
#check @SunYuan.ScaledWells.scaled_counterexample
#check @secondOrderStepRule_unit_converges_iff
#check @secondOrderStepRule_unit_converges_of_no_chords
#check @secondOrderStepRule_scaled_iff_weight
#check @secondOrderStepRule_scaled_of_decrease

noncomputable section
open Filter
section
variable {n : ℕ}
local notation "Point" => EuclideanSpace ℝ (Fin n)

-- S-011-L35
recall _root_.secondOrderStepRule_tendsto_of_finiteStationaryPoints {D : Set Point} {f : Point → ℝ} {x s d : ℕ → Point} {α : ℕ → ℝ}
    {backtrackingExponent : ℕ → ℕ} {leastEigenvalueSeq : ℕ → ℝ}
    {x₀ : Point} {ρ σ γ : ℝ}
    (hD : IsOpen D)
    (hC2 : ContDiffOn ℝ 2 f D)
    (hLevelCompact : IsCompact (negativeCurvatureLevelSet D f x₀))
    (hStationaryFinite : Set.Finite (negativeCurvatureStationaryPointsInLevelSet D f x₀))
    (hSeparate : SeparatesStationaryKernelChords D f x₀ γ)
    (hSeq : IsNegativeCurvatureDirectionSequenceOn f D x₀ x s d α ρ σ)
    (hLineSearch :
      IsNegativeCurvatureLineSearchSequence f x s d backtrackingExponent x₀ ρ γ)
    (hα : ∀ k, α k = γ ^ backtrackingExponent k)
    (hLeastEigenvalue :
      ∀ k,
        IsLeast
          {μ : ℝ |
            Module.End.HasEigenvalue (Matrix.toEuclideanLin (hessianMatrixAt f (x k))) μ}
          (leastEigenvalueSeq k))
    (hLeastEigenDirection :
      ∀ k, hessianAt f (x k) (d k) = leastEigenvalueSeq k • d k) :
    ∃ xStar : Point, xStar ∈ negativeCurvatureLevelSet D f x₀ ∧
      Tendsto x atTop (nhds xStar)

-- S-011-L49
recall _root_.secondOrderStepRule_limit_stationary {D : Set Point} {f : Point → ℝ} {x s d : ℕ → Point} {α : ℕ → ℝ}
    {backtrackingExponent : ℕ → ℕ} {leastEigenvalueSeq : ℕ → ℝ}
    {x₀ xStar : Point} {ρ σ γ : ℝ}
    (hD : IsOpen D)
    (hC2 : ContDiffOn ℝ 2 f D)
    (hLevelCompact : IsCompact (negativeCurvatureLevelSet D f x₀))
    (hStationaryFinite : Set.Finite (negativeCurvatureStationaryPointsInLevelSet D f x₀))
    (hSeq : IsNegativeCurvatureDirectionSequenceOn f D x₀ x s d α ρ σ)
    (hLineSearch :
      IsNegativeCurvatureLineSearchSequence f x s d backtrackingExponent x₀ ρ γ)
    (hα : ∀ k, α k = γ ^ backtrackingExponent k)
    (hLeastEigenvalue :
      ∀ k,
        IsLeast
          {μ : ℝ |
            Module.End.HasEigenvalue (Matrix.toEuclideanLin (hessianMatrixAt f (x k))) μ}
          (leastEigenvalueSeq k))
    (hLeastEigenDirection :
      ∀ k, hessianAt f (x k) (d k) = leastEigenvalueSeq k • d k)
    (hx : Tendsto x atTop (nhds xStar)) :
    IsStationaryPoint f xStar

-- S-011-L63
recall _root_.hasPositiveSemidefiniteHessianAt_limit_of_secondOrderStepRule {D : Set Point} {f : Point → ℝ} {x s d : ℕ → Point} {α : ℕ → ℝ}
    {backtrackingExponent : ℕ → ℕ} {leastEigenvalueSeq : ℕ → ℝ}
    {x₀ xStar : Point} {ρ σ γ : ℝ}
    (hD : IsOpen D)
    (hC2 : ContDiffOn ℝ 2 f D)
    (hLevelCompact : IsCompact (negativeCurvatureLevelSet D f x₀))
    (hStationaryFinite : Set.Finite (negativeCurvatureStationaryPointsInLevelSet D f x₀))
    (hSeq : IsNegativeCurvatureDirectionSequenceOn f D x₀ x s d α ρ σ)
    (hLineSearch :
      IsNegativeCurvatureLineSearchSequence f x s d backtrackingExponent x₀ ρ γ)
    (hα : ∀ k, α k = γ ^ backtrackingExponent k)
    (hLeastEigenvalue :
      ∀ k,
        IsLeast
          {μ : ℝ |
            Module.End.HasEigenvalue (Matrix.toEuclideanLin (hessianMatrixAt f (x k))) μ}
          (leastEigenvalueSeq k))
    (hLeastEigenDirection :
      ∀ k, hessianAt f (x k) (d k) = leastEigenvalueSeq k • d k)
    (hx : Tendsto x atTop (nhds xStar)) :
    HasPositiveSemidefiniteHessianAt f xStar

-- S-011-L76
recall _root_.hessianMatrix_posSemidef_at_limit_of_secondOrderStepRule {D : Set Point} {f : Point → ℝ} {x s d : ℕ → Point} {α : ℕ → ℝ}
    {backtrackingExponent : ℕ → ℕ} {leastEigenvalueSeq : ℕ → ℝ}
    {x₀ xStar : Point} {ρ σ γ : ℝ}
    (hD : IsOpen D)
    (hC2 : ContDiffOn ℝ 2 f D)
    (hLevelCompact : IsCompact (negativeCurvatureLevelSet D f x₀))
    (hStationaryFinite : Set.Finite (negativeCurvatureStationaryPointsInLevelSet D f x₀))
    (hSeq : IsNegativeCurvatureDirectionSequenceOn f D x₀ x s d α ρ σ)
    (hLineSearch :
      IsNegativeCurvatureLineSearchSequence f x s d backtrackingExponent x₀ ρ γ)
    (hα : ∀ k, α k = γ ^ backtrackingExponent k)
    (hLeastEigenvalue :
      ∀ k,
        IsLeast
          {μ : ℝ |
            Module.End.HasEigenvalue (Matrix.toEuclideanLin (hessianMatrixAt f (x k))) μ}
          (leastEigenvalueSeq k))
    (hLeastEigenDirection :
      ∀ k, hessianAt f (x k) (d k) = leastEigenvalueSeq k • d k)
    (hx : Tendsto x atTop (nhds xStar)) :
    (hessianMatrixAt f xStar).PosSemidef

-- S-011-L92
recall _root_.hessianAt_hasZeroEigenvalue_at_limit_of_secondOrderStepRule {D : Set Point} {f : Point → ℝ} {x s d : ℕ → Point} {α : ℕ → ℝ}
    {backtrackingExponent : ℕ → ℕ} {leastEigenvalueSeq : ℕ → ℝ}
    {x₀ xStar : Point} {ρ σ γ : ℝ}
    (hD : IsOpen D)
    (hC2 : ContDiffOn ℝ 2 f D)
    (hLevelCompact : IsCompact (negativeCurvatureLevelSet D f x₀))
    (hStationaryFinite : Set.Finite (negativeCurvatureStationaryPointsInLevelSet D f x₀))
    (hSeq : IsNegativeCurvatureDirectionSequenceOn f D x₀ x s d α ρ σ)
    (hLineSearch :
      IsNegativeCurvatureLineSearchSequence f x s d backtrackingExponent x₀ ρ γ)
    (hα : ∀ k, α k = γ ^ backtrackingExponent k)
    (hLeastEigenvalue :
      ∀ k,
        IsLeast
          {μ : ℝ |
            Module.End.HasEigenvalue (Matrix.toEuclideanLin (hessianMatrixAt f (x k))) μ}
          (leastEigenvalueSeq k))
    (hLeastEigenDirection :
      ∀ k, hessianAt f (x k) (d k) = leastEigenvalueSeq k • d k)
    (hx : Tendsto x atTop (nhds xStar))
    (hFrequently_non_posSemidef :
      Set.Infinite {k : ℕ | ¬ HasPositiveSemidefiniteHessianAt f (x k)}) :
    Module.End.HasEigenvalue (hessianAt f xStar).toLinearMap 0

-- S-011-L110
recall _root_.hessianMatrix_hasZeroEigenvalue_at_limit_of_secondOrderStepRule {D : Set Point} {f : Point → ℝ} {x s d : ℕ → Point} {α : ℕ → ℝ}
    {backtrackingExponent : ℕ → ℕ} {leastEigenvalueSeq : ℕ → ℝ}
    {x₀ xStar : Point} {ρ σ γ : ℝ}
    (hD : IsOpen D)
    (hC2 : ContDiffOn ℝ 2 f D)
    (hLevelCompact : IsCompact (negativeCurvatureLevelSet D f x₀))
    (hStationaryFinite : Set.Finite (negativeCurvatureStationaryPointsInLevelSet D f x₀))
    (hSeq : IsNegativeCurvatureDirectionSequenceOn f D x₀ x s d α ρ σ)
    (hLineSearch :
      IsNegativeCurvatureLineSearchSequence f x s d backtrackingExponent x₀ ρ γ)
    (hα : ∀ k, α k = γ ^ backtrackingExponent k)
    (hLeastEigenvalue :
      ∀ k,
        IsLeast
          {μ : ℝ |
            Module.End.HasEigenvalue (Matrix.toEuclideanLin (hessianMatrixAt f (x k))) μ}
          (leastEigenvalueSeq k))
    (hLeastEigenDirection :
      ∀ k, hessianAt f (x k) (d k) = leastEigenvalueSeq k • d k)
    (hx : Tendsto x atTop (nhds xStar))
    (hFrequently_non_posSemidef :
      Set.Infinite {k : ℕ | ¬ (hessianMatrixAt f (x k)).PosSemidef}) :
    Module.End.HasEigenvalue
      (Matrix.toEuclideanLin (hessianMatrixAt f xStar))
      0

end
end
