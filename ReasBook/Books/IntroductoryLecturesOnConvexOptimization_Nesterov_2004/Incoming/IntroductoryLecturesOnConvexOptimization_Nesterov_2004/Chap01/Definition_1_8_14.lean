/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Matrix.Hermitian
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap01.Definition_1_8_11
import ReasLib.Analysis.Matrix.EuclideanAction
import ReasLib.Optimization.BFGS.InverseUpdate

open Matrix InnerProductSpace LinearMap
open scoped Matrix

variable {n : ℕ}

/-
IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap01/Definition_1_8_14.lean
Definition 1.8.14. For the current inverse-Hessian approximation `Hₖ`, gradient difference
`γₖ`, and step `δₖ`, the Broyden–Fletcher–Goldfarb–Shanno correction is
`ΔHₖ = (βₖ / ⟪γₖ, δₖ⟫) δₖ δₖᵀ - (Hₖ γₖ δₖᵀ + δₖ γₖᵀ Hₖ) / ⟪γₖ, δₖ⟫`,
where `βₖ = 1 + ⟪Hₖ γₖ, γₖ⟫ / ⟪γₖ, δₖ⟫` and `Hₖ₊₁ = Hₖ + ΔHₖ`.
The secant equation sends `γₖ` to `δₖ` when their pairing is nonzero.
-/
#check (_root_.BFGS.inverseCorrection :
  Matrix (Fin n) (Fin n) ℝ → EuclideanSpace ℝ (Fin n) →
    EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)

#check (_root_.BFGS.inverseCorrection_toEuclideanLin :
  ∀ (Hk : Matrix (Fin n) (Fin n) ℝ) (γk δk : EuclideanSpace ℝ (Fin n)),
    (BFGS.inverseCorrection Hk γk δk).toEuclideanLin =
        let H := Hk.toEuclideanLin
        let rho : ℝ := (inner ℝ γk δk)⁻¹
        let hγ := H γk
        let beta := 1 + inner ℝ hγ γk * rho
        (beta * rho) • rankOne ℝ δk δk -
          rho • (rankOne ℝ hγ δk + rankOne ℝ δk (adjoint H γk)))

#check (_root_.BFGS.inverseUpdate :
  Matrix (Fin n) (Fin n) ℝ → EuclideanSpace ℝ (Fin n) →
    EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)

#check (_root_.BFGS.inverseUpdate_toEuclideanLin :
  ∀ (Hk : Matrix (Fin n) (Fin n) ℝ) (γk δk : EuclideanSpace ℝ (Fin n)),
    (BFGS.inverseUpdate Hk γk δk).toEuclideanLin =
        let H := Hk.toEuclideanLin
        let rho : ℝ := (inner ℝ γk δk)⁻¹
        let hγ := H γk
        let beta := 1 + inner ℝ hγ γk * rho
        H + (beta * rho) • rankOne ℝ δk δk -
          rho • (rankOne ℝ hγ δk + rankOne ℝ δk (adjoint H γk)))

#check (_root_.BFGS.inverseUpdate_toEuclideanLin_factorized :
  ∀ (Hk : Matrix (Fin n) (Fin n) ℝ) (γk δk : EuclideanSpace ℝ (Fin n))
      (_ : Hk.IsSymm),
    (BFGS.inverseUpdate Hk γk δk).toEuclideanLin =
        let H := Hk.toEuclideanLin
        let rho : ℝ := (inner ℝ γk δk)⁻¹
        (((1 : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) - rho • rankOne ℝ δk γk) * H *
          ((1 : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) - rho • rankOne ℝ γk δk)) +
          rho • rankOne ℝ δk δk)

#check (_root_.BFGS.inverseUpdate_inner_pos :
  ∀ (Hk : Matrix (Fin n) (Fin n) ℝ) (γk δk : EuclideanSpace ℝ (Fin n)) (_ : Hk.PosDef)
      (_ : 0 < inner ℝ γk δk) {x : EuclideanSpace ℝ (Fin n)},
    x ≠ 0 → 0 < inner ℝ x ((BFGS.inverseUpdate Hk γk δk).toEuclideanLin x))

#check (_root_.BFGS.inverseUpdate_isSymm :
  ∀ (Hk : Matrix (Fin n) (Fin n) ℝ) (γk δk : EuclideanSpace ℝ (Fin n)) (_ : Hk.IsSymm),
    (BFGS.inverseUpdate Hk γk δk).IsSymm)

#check (_root_.Matrix.inner_toEuclideanLin_eq_dotProduct_mulVec :
  ∀ (A : Matrix (Fin n) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)),
    inner ℝ x (A.toEuclideanLin x) = x.ofLp ⬝ᵥ A *ᵥ x.ofLp)

#check (_root_.BFGS.inverseUpdate_posDef :
  ∀ (Hk : Matrix (Fin n) (Fin n) ℝ) (γk δk : EuclideanSpace ℝ (Fin n)) (_ : Hk.PosDef)
      (_ : 0 < inner ℝ γk δk),
    (BFGS.inverseUpdate Hk γk δk).PosDef)

#check (_root_.BFGS.inverseUpdate_secant :
  ∀ (Hk : Matrix (Fin n) (Fin n) ℝ) (γk δk : EuclideanSpace ℝ (Fin n))
      (_ : inner ℝ γk δk ≠ 0),
    (BFGS.inverseUpdate Hk γk δk).toEuclideanLin γk = δk)

#check (_root_.BFGS.inverseUpdate_step_secant :
  ∀ (xk xNext gk gNext : EuclideanSpace ℝ (Fin n)) (Hk : Matrix (Fin n) (Fin n) ℝ)
      (_ : inner ℝ (gNext - gk) (xNext - xk) ≠ 0),
    (BFGS.inverseUpdate Hk (gNext - gk) (xNext - xk)).toEuclideanLin (gNext - gk) =
        xNext - xk)

/-- The Euclidean quadratic form of a real matrix on `Fin n` equals its coordinate
quadratic form. -/
theorem inner_toEuclideanLin_eq_dotProduct_mulVec
    (A : Matrix (Fin n) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    inner ℝ x (A.toEuclideanLin x) = x.ofLp ⬝ᵥ A *ᵥ x.ofLp :=
  Matrix.inner_toEuclideanLin_eq_dotProduct_mulVec A x
