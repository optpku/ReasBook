/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter01.Definition_1_4_3
import SunYuanOptimizationTheoryMethods.Chapter02.Definition_2_2_extra_1
import ReasLib.Optimization.Algorithms.Newton.ModifiedConvergence

open Filter
open scoped Gradient Topology

/- OptimizationTheoryAndMethods_SunYuan_2006:Chap03/Theorem_3_3_4.lean
Theorem 3.3.4 uses the uniform descent estimate (3.3.16) recalled in
Example 3.3.3 (7). A single `κ > 0` gives
`-⟪∇ f (x_k), d_k⟫ / ‖d_k‖ ≥ (1 / κ) * ‖∇ f (x_k)‖`
at every nonstationary step. The certified run records this estimate
alongside the modified Newton iterates, corrected Hessians and exact
line-search steps. The estimate supplies the uniform angle margin for the
Chapter 2 exact-line-search convergence argument. -/
#check (_root_.Newton.ModifiedRunWithUniformDescent.gradient_tendsto_zero :
  ∀ {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (D : Set (EuclideanSpace ℝ (Fin n)))
    (A : Newton.ModifiedRunWithUniformDescent n f),
    IsOpen D → ContDiffOn ℝ 2 f D →
      IsCompact (D ∩ {x | f x ≤ f A.x0}) →
      (∀ k, A.iterates k ∈ D) →
      Tendsto (fun k ↦ ∇ f (A.iterates k)) atTop (𝓝 0))
