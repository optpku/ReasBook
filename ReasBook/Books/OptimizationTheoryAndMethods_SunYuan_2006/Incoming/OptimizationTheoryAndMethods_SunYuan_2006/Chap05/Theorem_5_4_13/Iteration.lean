/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import Incoming.OptimizationTheoryAndMethods_SunYuan_2006.Compat
import SunYuanOptimizationTheoryMethods.Chapter05.Definition_5_1_extra_4
import SunYuanOptimizationTheoryMethods.Chapter05.Theorem_5_4_9.Iteration
import ReasLib.Analysis.Calculus.FDeriv.Matrix
import ReasLib.Optimization.Broyden.RankOneIteration

/- OptimizationTheoryAndMethods_SunYuan_2006:Chap05/Theorem_5_4_13/Iteration.lean
Starting at `x0`, `B0`, the sequences follow the Jacobian-side quasi-Newton step (5.4.63)
and the Broyden rank-one matrix update (5.4.64) at each stage. -/
#check (_root_.Broyden.RankOne.IsGeneratedIteration :
  ∀ {n : ℕ}, (EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) →
    EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ →
    (ℕ → EuclideanSpace ℝ (Fin n)) → (ℕ → Matrix (Fin n) (Fin n) ℝ) → Prop)

#check (_root_.Broyden.RankOne.nextIterate :
  ∀ {n : ℕ}, (EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) →
    EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ → EuclideanSpace ℝ (Fin n))

#check (_root_.Broyden.RankOne.domain :
  ∀ {n : ℕ}, Set (EuclideanSpace ℝ (Fin n)) →
    Set (EuclideanSpace ℝ (Fin n) × (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))))

#check (_root_.Broyden.RankOne.mem_domain :
  ∀ {n : ℕ} (D : Set (EuclideanSpace ℝ (Fin n))) (x : EuclideanSpace ℝ (Fin n))
    (B : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)),
    (x, B) ∈ Broyden.RankOne.domain D ↔ x ∈ D)

#check (_root_.Broyden.RankOne.updateFunction :
  ∀ {n : ℕ}, (EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) →
    JacobianUpdateFunction (EuclideanSpace ℝ (Fin n)))

#check (_root_.Broyden.RankOne.mem_updateFunction_iff :
  ∀ {n : ℕ} (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n))
    (B BNext : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)),
    BNext ∈ Broyden.RankOne.updateFunction F x B ↔
      BNext = (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ))
        (broydenRankOneUpdate ((Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)).symm B)
          (quasiNewtonNextIterate F x B - x) (F (quasiNewtonNextIterate F x B) - F x)))

/- Well-definedness also requires membership in `D` and invertibility at each stage.
The exact start `x₀ = x*` is allowed by the total recursion. -/
#check (_root_.Broyden.RankOne.IsWellDefinedIteration :
  ∀ {n : ℕ}, Set (EuclideanSpace ℝ (Fin n)) →
    (EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) →
    EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ →
    (ℕ → EuclideanSpace ℝ (Fin n)) → (ℕ → Matrix (Fin n) (Fin n) ℝ) → Prop)

#check (_root_.Broyden.RankOne.IsGeneratedIteration.toWellDefined :
  ∀ {n : ℕ} {D : Set (EuclideanSpace ℝ (Fin n))}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x0 : EuclideanSpace ℝ (Fin n)} {B0 : Matrix (Fin n) (Fin n) ℝ}
    {x : ℕ → EuclideanSpace ℝ (Fin n)} {B : ℕ → Matrix (Fin n) (Fin n) ℝ},
    Broyden.RankOne.IsGeneratedIteration F x0 B0 x B →
    (∀ k : ℕ, x k ∈ D) → (∀ k : ℕ, ((Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)) (B k)).IsInvertible) →
    Broyden.RankOne.IsWellDefinedIteration D F x0 B0 x B)

#check (_root_.Broyden.RankOne.IsWellDefinedIteration.toJacobian :
  ∀ {n : ℕ} {D : Set (EuclideanSpace ℝ (Fin n))}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x0 : EuclideanSpace ℝ (Fin n)} {B0 : Matrix (Fin n) (Fin n) ℝ}
    {x : ℕ → EuclideanSpace ℝ (Fin n)} {B : ℕ → Matrix (Fin n) (Fin n) ℝ},
    Broyden.RankOne.IsWellDefinedIteration D F x0 B0 x B →
    JacobianQuasiNewtonIteration D F (Broyden.RankOne.domain D)
      (Broyden.RankOne.updateFunction F) x0 ((Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)) B0))

#check (_root_.Broyden.RankOne.IsWellDefinedIteration.stepSpec :
  ∀ {n : ℕ} {D : Set (EuclideanSpace ℝ (Fin n))}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x0 : EuclideanSpace ℝ (Fin n)} {B0 : Matrix (Fin n) (Fin n) ℝ}
    {x : ℕ → EuclideanSpace ℝ (Fin n)} {B : ℕ → Matrix (Fin n) (Fin n) ℝ},
    Broyden.RankOne.IsWellDefinedIteration D F x0 B0 x B → ∀ k : ℕ,
      x k ∈ D ∧
      (x k, (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)) (B k)) ∈ Broyden.RankOne.domain D ∧
      x (k + 1) = Broyden.RankOne.nextIterate F (x k) (B k) ∧
      (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)) (B (k + 1)) ∈
        Broyden.RankOne.updateFunction F (x k) ((Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)) (B k)))
