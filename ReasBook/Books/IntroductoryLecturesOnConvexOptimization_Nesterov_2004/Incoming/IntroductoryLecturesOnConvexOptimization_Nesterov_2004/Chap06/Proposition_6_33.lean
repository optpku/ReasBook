/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap06.Definition_6_42
import ReasLib.Analysis.Matrix.PowerTrace

open Matrix
open scoped RealSymmetricMatrixSpace

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap06/Proposition_6_33.lean
For `k ≥ 1`, the trace-power map `π[k]` on `𝕊^n` is twice continuously
Fréchet differentiable. Its first directional derivative is the Frobenius
pairing with the preceding power, scaled by `k`. Its second directional
derivative is the trace sum of the transposed matrix power insertions paired
with the repeated direction. These formulas use the ambient map
`A ↦ trace (A^k)` restricted to the intrinsic symmetric space, with the
symmetric power induced by the ambient power. -/
#check (_root_.RealSymmetricMatrixSpace.powerTrace_contDiff :
  ∀ {n : ℕ} (k : ℕ) (_ : 1 ≤ k),
    ContDiff ℝ 2 (π[k] : 𝕊^n → ℝ))

#check (_root_.RealSymmetricMatrixSpace.powerTrace_fderiv_eq_frobenius :
  ∀ {n : ℕ} (k : ℕ) (_ : 1 ≤ k) (X H : 𝕊^n),
    fderiv ℝ (π[k] : 𝕊^n → ℝ) X H = (k : ℝ) * ⟪X ^ (k - 1), H⟫_F)

#check (_root_.RealSymmetricMatrixSpace.powerTrace_iteratedFDeriv_two_eq_frobenius_sum :
  ∀ {n : ℕ} (k : ℕ) (_ : 1 ≤ k) (X H : 𝕊^n),
    iteratedFDeriv ℝ 2 (π[k] : 𝕊^n → ℝ) X ![H, H] =
      (k : ℝ) *
        (Finset.range (k - 1)).sum fun p ↦
          Matrix.trace
            (((((X ^ p : 𝕊^n) : Matrix (Fin n) (Fin n) ℝ) * (H : Matrix (Fin n) (Fin n) ℝ) *
                ((X ^ (k - 2 - p) : 𝕊^n) : Matrix (Fin n) (Fin n) ℝ))ᵀ) *
              (H : Matrix (Fin n) (Fin n) ℝ)))
