/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import Incoming.OptimizationTheoryAndMethods_SunYuan_2006.Compat
import SunYuanOptimizationTheoryMethods.Chapter01.Definition_1_2_1
import ReasLib.Optimization.Algorithms.TrustRegion.GaussNewtonFeasibility

open ReasLib.Optimization.Constraints ReasLib.Optimization.TrustRegion

/- OptimizationTheoryAndMethods_SunYuan_2006:Chap13/Definition_13_3_extra_1.lean
In (13.3.10), a Gauss–Newton step minimizes the Euclidean norm of the coordinatewise negative
part of the linearized residual and has least Euclidean norm among the global minimizers.
For positive scaling, if the step satisfies the unscaled inequalities, the inequality-only
Euclidean trust-region system (13.3.7)–(13.3.9) is feasible exactly when
`θk * ‖dGN‖ ≤ Δk` as in (13.3.11).
-/
#check (@_root_.ReasLib.Optimization.TrustRegion.scaledFeasible_iff_gaussNewtonStep_norm :
  ∀ {m n : ℕ} (ck : EuclideanSpace ℝ (Fin m)) (Ak : Matrix (Fin n) (Fin m) ℝ) (θk Δk : ℝ)
    (dGN : EuclideanSpace ℝ (Fin n))
    (_ : 0 < θk)
    (_ : IsGaussNewtonStep ck Ak dGN)
    (_ : ∀ i : Fin m, 0 ≤ linearizedResidual ck Ak dGN i),
    (∃ d : EuclideanSpace ℝ (Fin n), d ∈ scaledFeasibleSet l2Norm 0 Δk θk ck Ak) ↔
    θk * ‖dGN‖ ≤ Δk)

#check _root_.ReasLib.Optimization.TrustRegion.IsGaussNewtonStep

#check (@_root_.ReasLib.Optimization.TrustRegion.isGaussNewtonStep_iff_isMinOn :
  ∀ {m n : ℕ} (ck : EuclideanSpace ℝ (Fin m)) (Ak : Matrix (Fin n) (Fin m) ℝ)
    (dGN : EuclideanSpace ℝ (Fin n)),
    IsGaussNewtonStep ck Ak dGN ↔
    IsMinOn (gaussNewtonResidual ck Ak) Set.univ dGN ∧
      ∀ d : EuclideanSpace ℝ (Fin n),
        ∀ _ : IsMinOn (gaussNewtonResidual ck Ak) Set.univ d,
          ‖dGN‖ ≤ ‖d‖)

#check (@_root_.ReasLib.Optimization.TrustRegion.isGaussNewtonStep_iff :
  ∀ {m n : ℕ} (ck : EuclideanSpace ℝ (Fin m)) (Ak : Matrix (Fin n) (Fin m) ℝ)
    (dGN : EuclideanSpace ℝ (Fin n)),
    IsGaussNewtonStep ck Ak dGN ↔
    (∀ d : EuclideanSpace ℝ (Fin n),
      gaussNewtonResidual ck Ak dGN ≤
        gaussNewtonResidual ck Ak d) ∧
      ∀ d : EuclideanSpace ℝ (Fin n),
        (∀ d' : EuclideanSpace ℝ (Fin n),
          gaussNewtonResidual ck Ak d ≤
            gaussNewtonResidual ck Ak d') →
          ‖dGN‖ ≤ ‖d‖)

#check (@_root_.ReasLib.Optimization.TrustRegion.gaussNewtonStep_feasible_of_scaledFeasible :
  ∀ {m n : ℕ} (ck : EuclideanSpace ℝ (Fin m)) (Ak : Matrix (Fin n) (Fin m) ℝ) (θk Δk : ℝ)
    (dGN : EuclideanSpace ℝ (Fin n))
    (_ : 0 < θk)
    (_ : IsGaussNewtonStep ck Ak dGN)
    (_ : ∃ d : EuclideanSpace ℝ (Fin n), d ∈ scaledFeasibleSet l2Norm 0 Δk θk ck Ak),
    ∀ i : Fin m, 0 ≤ linearizedResidual ck Ak dGN i)

#check _root_.ReasLib.Optimization.Constraints.linearizedResidual

#check (@_root_.ReasLib.Optimization.Constraints.linearizedResidual_apply :
  ∀ {m n : ℕ} (c : EuclideanSpace ℝ (Fin m)) (A : Matrix (Fin n) (Fin m) ℝ)
    (d : EuclideanSpace ℝ (Fin n)) (i : Fin m),
    linearizedResidual c A d i = c i + (Matrix.toEuclideanLin A.transpose d) i)

#check (@_root_.ReasLib.Optimization.Constraints.linearizedResidual_smul :
  ∀ {m n : ℕ} (ck : EuclideanSpace ℝ (Fin m)) (Ak : Matrix (Fin n) (Fin m) ℝ) (θ : ℝ)
    (d : EuclideanSpace ℝ (Fin n)),
    linearizedResidual (θ • ck) Ak (θ • d) =
    θ • linearizedResidual ck Ak d)

#check (@_root_.ReasLib.Optimization.Constraints.linearizedResidual_inv_smul :
  ∀ {m n : ℕ} (ck : EuclideanSpace ℝ (Fin m)) (Ak : Matrix (Fin n) (Fin m) ℝ) (θ : ℝ)
    (d : EuclideanSpace ℝ (Fin n)) (_ : θ ≠ 0),
    linearizedResidual ck Ak (θ⁻¹ • d) =
    θ⁻¹ • linearizedResidual (θ • ck) Ak d)

#check _root_.ReasLib.Optimization.Constraints.coordinateNegPart

#check _root_.ReasLib.Optimization.Constraints.euclideanNegPart

#check _root_.ReasLib.Optimization.Constraints.coordinateNegPart_apply

#check _root_.ReasLib.Optimization.TrustRegion.InTrustRegion

#check (@_root_.ReasLib.Optimization.TrustRegion.inTrustRegion_iff :
  ∀ {n : ℕ} (ρ : (Fin n → ℝ) → ℝ) [IsVectorNorm ρ] (Δ : ℝ) (d : EuclideanSpace ℝ (Fin n)),
    InTrustRegion ρ Δ d ↔ ρ d.ofLp ≤ Δ)

#check _root_.ReasLib.Optimization.TrustRegion.ScaledLinearizedFeasible

#check (@_root_.ReasLib.Optimization.TrustRegion.scaledLinearizedFeasible_iff :
  ∀ {m n : ℕ} (eqCount : ℕ) (θ : ℝ) (c : EuclideanSpace ℝ (Fin m)) (A : Matrix (Fin n) (Fin m) ℝ)
    (d : EuclideanSpace ℝ (Fin n)),
    ScaledLinearizedFeasible eqCount θ c A d ↔
    (∀ i : Fin m, i.1 < eqCount → linearizedResidual (θ • c) A d i = 0) ∧
      ∀ i : Fin m, eqCount ≤ i.1 → 0 ≤ linearizedResidual (θ • c) A d i)

#check _root_.ReasLib.Optimization.TrustRegion.scaledFeasibleSet

#check (@_root_.ReasLib.Optimization.TrustRegion.mem_scaledFeasibleSet_iff :
  ∀ {m n : ℕ} (ρ : (Fin n → ℝ) → ℝ) [IsVectorNorm ρ] (eqCount : ℕ) (Δ θ : ℝ)
    (c : EuclideanSpace ℝ (Fin m)) (A : Matrix (Fin n) (Fin m) ℝ)
    (d : EuclideanSpace ℝ (Fin n)),
    d ∈ scaledFeasibleSet ρ eqCount Δ θ c A ↔
    InTrustRegion ρ Δ d ∧
      ScaledLinearizedFeasible eqCount θ c A d)

#check (@_root_.ReasLib.Optimization.TrustRegion.scaledLinearizedFeasible_zero_iff :
  ∀ {m n : ℕ} (ck : EuclideanSpace ℝ (Fin m)) (Ak : Matrix (Fin n) (Fin m) ℝ) (θk : ℝ)
    (d : EuclideanSpace ℝ (Fin n)),
    ScaledLinearizedFeasible 0 θk ck Ak d ↔
    ∀ i : Fin m, 0 ≤ linearizedResidual (θk • ck) Ak d i)

#check (@_root_.ReasLib.Optimization.TrustRegion.mem_scaledFeasibleSet_l2_zero_iff :
  ∀ {m n : ℕ} (ck : EuclideanSpace ℝ (Fin m)) (Ak : Matrix (Fin n) (Fin m) ℝ) (θk Δk : ℝ)
    (d : EuclideanSpace ℝ (Fin n)),
    d ∈ scaledFeasibleSet l2Norm 0 Δk θk ck Ak ↔
    ‖d‖ ≤ Δk ∧
      ∀ i : Fin m, 0 ≤ linearizedResidual (θk • ck) Ak d i)

#check _root_.ReasLib.Optimization.TrustRegion.gaussNewtonResidual

#check (@_root_.ReasLib.Optimization.TrustRegion.gaussNewtonResidual_eq :
  ∀ {m n : ℕ} (ck : EuclideanSpace ℝ (Fin m)) (Ak : Matrix (Fin n) (Fin m) ℝ)
    (d : EuclideanSpace ℝ (Fin n)),
    gaussNewtonResidual ck Ak d =
    ‖coordinateNegPart (linearizedResidual ck Ak d)‖)

#check (@_root_.ReasLib.Optimization.TrustRegion.IsGaussNewtonStep.isMinOn :
  ∀ {m n : ℕ} {ck : EuclideanSpace ℝ (Fin m)} {Ak : Matrix (Fin n) (Fin m) ℝ}
    {dGN : EuclideanSpace ℝ (Fin n)} (_ : IsGaussNewtonStep ck Ak dGN),
    IsMinOn (gaussNewtonResidual ck Ak) Set.univ dGN)

#check (@_root_.ReasLib.Optimization.TrustRegion.IsGaussNewtonStep.norm_le_of_isMinOn :
  ∀ {m n : ℕ} {ck : EuclideanSpace ℝ (Fin m)} {Ak : Matrix (Fin n) (Fin m) ℝ}
    {dGN : EuclideanSpace ℝ (Fin n)} (_ : IsGaussNewtonStep ck Ak dGN)
    (d : EuclideanSpace ℝ (Fin n)) (_ : IsMinOn (gaussNewtonResidual ck Ak) Set.univ d),
    ‖dGN‖ ≤ ‖d‖)

#check (@_root_.ReasLib.Optimization.TrustRegion.gaussNewtonResidual_eq_zero_iff :
  ∀ {m n : ℕ} (ck : EuclideanSpace ℝ (Fin m)) (Ak : Matrix (Fin n) (Fin m) ℝ)
    (d : EuclideanSpace ℝ (Fin n)),
    gaussNewtonResidual ck Ak d = 0 ↔
    ∀ i : Fin m, 0 ≤ linearizedResidual ck Ak d i)

section

variable {m n : ℕ} (ck : EuclideanSpace ℝ (Fin m)) (Ak : Matrix (Fin n) (Fin m) ℝ)
  (dGN : EuclideanSpace ℝ (Fin n))

-- Gauss–Newton step evidence is proposition-valued and therefore subsingleton.
#check (inferInstance : Subsingleton (IsGaussNewtonStep ck Ak dGN))

end
