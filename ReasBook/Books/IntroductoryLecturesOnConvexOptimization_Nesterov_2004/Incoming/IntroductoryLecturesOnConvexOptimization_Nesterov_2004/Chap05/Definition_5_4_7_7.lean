/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Compat
import ReasLib.Analysis.Convex.LpEpigraph

open scoped BigOperators

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap05/Definition_5_4_7_7.lean
The logarithmic barrier Ψ_α on the strict lifted domain 𝓗_P is the restriction of the
sum of the scalar power-cone logarithmic barriers. The strict domain requires each
coordinate triple to lie in the scalar power-cone interior, positive shared scale τ,
and normalization by the sum of the base coordinates. The positivity requirement
also applies when the coordinate index is empty.
-/
#check (_root_.LpEpigraph.barrier : ∀ (n : ℕ) (α : ℝ), LpEpigraph.BarrierPoint n α → ℝ)

#check (_root_.LpEpigraph.liftDomain : ∀ (n : ℕ) (_ : ℝ),
  Set (ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)))

#check (_root_.LpEpigraph.barrierDomain : ∀ (n : ℕ) (_ : ℝ),
  Set (ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)))

#check (_root_.LpEpigraph.mem_barrierDomain_iff :
  ∀ (n : ℕ) (α τ : ℝ) (x z : EuclideanSpace ℝ (Fin n)),
    (τ, x, z) ∈ LpEpigraph.barrierDomain n α ↔
      (∀ i : Fin n, 0 < x i) ∧
        0 < τ ∧
          (∀ i : Fin n,
            0 < Real.rpow (x i) (2 * α) * Real.rpow τ (2 * (1 - α)) - (z i) ^ (2 : ℕ)) ∧
            (∑ i : Fin n, x i) = τ)

#check (_root_.LpEpigraph.barrier_apply_triple_formula :
  ∀ (n : ℕ) (α τ : ℝ) (x z : EuclideanSpace ℝ (Fin n))
    (h : (τ, x, z) ∈ LpEpigraph.barrierDomain n α),
    LpEpigraph.barrier n α ⟨(τ, x, z), h⟩ =
      -∑ i : Fin n,
        (Real.log
            (Real.rpow (x i) (2 * α) * Real.rpow τ (2 * (1 - α)) - (z i) ^ (2 : ℕ)) +
          Real.log (x i) + Real.log τ))
