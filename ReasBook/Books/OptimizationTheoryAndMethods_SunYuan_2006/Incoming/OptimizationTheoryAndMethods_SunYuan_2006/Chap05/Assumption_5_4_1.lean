/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import ReasLib.Optimization.QuasiNewton.LocalConvergence

-- Semantic recall: `lean_leansearch` surfaced local-inverse and local Lipschitz lemmas for
-- `ContDiffAt`/`ContDiffOn`, but no canonical bundled owner for this exact assumption package,
-- so this item keeps the source-faithful `ContDiffOn`/`fderiv` formulation explicit.

/- OptimizationTheoryAndMethods_SunYuan_2006:Chap05/Assumption_5_4_1.lean
Chapter05 Assumption 5.4.1: `F : ℝ^n → ℝ^n` is continuously differentiable on an open convex
set `D`, there is `xStar ∈ D` with `F xStar = 0` and invertible derivative `fderiv ℝ F xStar`,
and there is a constant `gamma` such that
`‖fderiv ℝ F x - fderiv ℝ F xStar‖ ≤ gamma * ‖x - xStar‖` for every `x ∈ D`. -/
#check (_root_.HasQuasiNewtonLocalConvergenceAssumptions :
  ∀ {n : ℕ}, Set (EuclideanSpace ℝ (Fin n)) →
    (EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) → Type)

#check (_root_.HasQuasiNewtonLocalConvergenceAssumptions.domainMembership :
  ∀ {n : ℕ} {D : Set (EuclideanSpace ℝ (Fin n))}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)},
    Membership (EuclideanSpace ℝ (Fin n)) (HasQuasiNewtonLocalConvergenceAssumptions D F))

#check (_root_.HasQuasiNewtonLocalConvergenceAssumptions.mem_iff :
  ∀ {n : ℕ} {D : Set (EuclideanSpace ℝ (Fin n))}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (h : HasQuasiNewtonLocalConvergenceAssumptions D F) (x : EuclideanSpace ℝ (Fin n)),
    HasQuasiNewtonLocalConvergenceAssumptions.domainMembership.mem h x ↔ x ∈ D)

#check (_root_.HasQuasiNewtonLocalConvergenceAssumptions.mem_xStar :
  ∀ {n : ℕ} {D : Set (EuclideanSpace ℝ (Fin n))}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (h : HasQuasiNewtonLocalConvergenceAssumptions D F),
    HasQuasiNewtonLocalConvergenceAssumptions.domainMembership.mem h h.xStar)

#check (_root_.HasQuasiNewtonLocalConvergenceAssumptions.xStarInDomain :
  ∀ {n : ℕ} {D : Set (EuclideanSpace ℝ (Fin n))}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)},
    HasQuasiNewtonLocalConvergenceAssumptions D F → D)

#check (_root_.HasQuasiNewtonLocalConvergenceAssumptions.referenceInverse :
  ∀ {n : ℕ} {D : Set (EuclideanSpace ℝ (Fin n))}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)},
    HasQuasiNewtonLocalConvergenceAssumptions D F →
      (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)))

#check (_root_.HasQuasiNewtonLocalConvergenceAssumptions.coe_xStarInDomain :
  ∀ {n : ℕ} {D : Set (EuclideanSpace ℝ (Fin n))}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (h : HasQuasiNewtonLocalConvergenceAssumptions D F),
    (h.xStarInDomain : EuclideanSpace ℝ (Fin n)) = h.xStar)

#check (_root_.HasQuasiNewtonLocalConvergenceAssumptions.xStarInDomain_mem :
  ∀ {n : ℕ} {D : Set (EuclideanSpace ℝ (Fin n))}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (h : HasQuasiNewtonLocalConvergenceAssumptions D F),
    (h.xStarInDomain : EuclideanSpace ℝ (Fin n)) ∈ D)
