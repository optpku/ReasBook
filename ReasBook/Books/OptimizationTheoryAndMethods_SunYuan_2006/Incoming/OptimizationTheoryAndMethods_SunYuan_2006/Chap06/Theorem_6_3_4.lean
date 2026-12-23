/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import ReasLib.Analysis.InnerProductSpace.FourthOrderTensor.Interpolation

/- OptimizationTheoryAndMethods_SunYuan_2006:Chap06/Theorem_6_3_4.lean
Chapter 6, Theorem 6.3.4. Let `s : Fin p → ℝⁿ` be linearly independent and let `β : ℝᵖ`.
With `M[i,j] = ((s i)ᵀ (s j))^4` and `γ = M⁻¹ β`, the solution of (6.3.41) is the
symmetric interpolant `V_c = ∑ k, γ[k] (s k ⊗ s k ⊗ s k ⊗ s k)`, which has least
Frobenius norm among all symmetric interpolants. As in Theorem 6.3.3, the dimension bound
`p ≤ n` follows from linear independence.
-/
#check (_root_.Tensor4.Quartic.interpolant_mem_and_isMinOn :
  ∀ {n p : ℕ} (s : Fin p → EuclideanSpace ℝ (Fin n)) (β : EuclideanSpace ℝ (Fin p)),
    LinearIndependent ℝ s →
    let Vc := Tensor4.Quartic.interpolant s β
    Vc ∈ Tensor4.Quartic.feasibleSet s β ∧
      IsMinOn (fun V ↦ V.frobeniusNorm) (Tensor4.Quartic.feasibleSet s β) Vc)
