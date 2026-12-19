/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import ReasLib.Optimization.Algorithms.Newton.Iteration

open scoped Gradient

-- Chapter 3 Newton-family owners keep the objective and canonical derivative data explicit.
-- This file keeps the source-facing matrix realization of the Hessian while tying it to `f`
-- through `HasGradientAt` and `HasFDerivAt (∇ f)`.

/- OptimizationTheoryAndMethods_SunYuan_2006:Chap03/Algorithm_3_2_1.lean
Chapter03 Algorithm 3.2.1: Newton's method for minimizing `f : ℝⁿ → ℝ` consists of a
tolerance `ε > 0`, an initial point `x₀`, iterates `x k`, Newton directions `s k`,
explicit gradient data `g k`, and Hessian matrices `G k` satisfying `x 0 = x₀`. At every
index `k`, `g k` is the gradient of `f` at `x k`; at every nonterminal index with
`ε < ‖g k‖`, `G k` is a Hessian matrix of `f` at `x k`, the Newton linear system
`(G k).mulVec (s k) = -g k` is solved, and the next iterate is updated by
`x (k + 1) = x k + s k`.
-/
#check (_root_.Newton.Iteration : (n : ℕ) → (EuclideanSpace ℝ (Fin n) → ℝ) → Type)

#check (_root_.Newton.Iteration.iterates :
  ∀ {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ},
    Newton.Iteration n f → ℕ → EuclideanSpace ℝ (Fin n))

#check (_root_.Newton.Iteration.iterates_apply :
  ∀ {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ} (A : Newton.Iteration n f) (k : ℕ),
    A.iterates k = A.x k)

#check (_root_.Newton.Iteration.gradient_eq :
  ∀ {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ} (A : Newton.Iteration n f) (k : ℕ),
    ∇ f (A.x k) = A.g k)

#check (_root_.Newton.Iteration.terminatedAt :
  ∀ {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ},
    Newton.Iteration n f → ℕ → Prop)

#check (_root_.Newton.Iteration.terminatedAt_iff :
  ∀ {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ} (A : Newton.Iteration n f) (k : ℕ),
    A.terminatedAt k ↔ ‖A.g k‖ ≤ A.ε)

#check (_root_.Newton.Iteration.step :
  ∀ {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ} (A : Newton.Iteration n f) {k : ℕ},
    A.ε < ‖A.g k‖ →
      HasFDerivAt (∇ f) (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (A.G k)) (A.x k) ∧
      (A.G k).mulVec (A.s k).ofLp = -(A.g k).ofLp ∧
      A.x (k + 1) = A.x k + A.s k)
