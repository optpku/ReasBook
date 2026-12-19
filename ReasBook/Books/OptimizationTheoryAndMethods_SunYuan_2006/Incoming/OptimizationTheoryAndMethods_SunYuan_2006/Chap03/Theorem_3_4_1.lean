/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import Incoming.OptimizationTheoryAndMethods_SunYuan_2006.Compat
import SunYuanOptimizationTheoryMethods.Chapter01.Definition_1_2_3
import ReasLib.Analysis.Calculus.FDeriv.Estimates
import ReasLib.Analysis.Calculus.FDeriv.Matrix
import ReasLib.Analysis.Calculus.FDeriv.FiniteDifference

universe u v

/- The forward finite-difference Jacobian matrix with common scalar step `h`.
-/
#check (_root_.finiteDifferenceJacobianMatrix : ∀
    {X : Type u} {Y : Type v} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {n m : ℕ}
    (e : Module.Basis (Fin n) ℝ X) (u : Module.Basis (Fin m) ℝ Y)
    (F : X → Y) (x : X) (h : ℝ),
    Matrix (Fin m) (Fin n) ℝ)

/- The Jacobian matrix of `F` at `x` in the chosen bases `e` and `u`.
-/
#check (_root_.fderivMatrix : ∀
    {X : Type u} {Y : Type v} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {n m : ℕ}
    (e : Module.Basis (Fin n) ℝ X) (u : Module.Basis (Fin m) ℝ Y)
    (F : X → Y) (x : X),
    Matrix (Fin m) (Fin n) ℝ)

/- Helper for Chapter03 Theorem 3.4.1: a Lipschitz bound on `fderiv ℝ F` along a convex segment
gives the standard quadratic first-order remainder estimate.
-/
#check (_root_.norm_sub_sub_fderiv_add_le_of_lipschitzOnWith : ∀
    {X : Type u} {Y : Type v}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (D : Set X)
    (F : X → Y)
    (x d : X)
    (γ : NNReal)
    (_hD_open : IsOpen D)
    (_hD_convex : Convex ℝ D)
    (_hx : x ∈ D)
    (_hF : DifferentiableOn ℝ F D)
    (_hLip : LipschitzOnWith γ (fderiv ℝ F) D)
    (_hxd : x + d ∈ D),
    ‖F (x + d) - F x - fderiv ℝ F x d‖ ≤ ((γ : ℝ) / 2) * ‖d‖ ^ 2)

/- Helper for Chapter03 Theorem 3.4.1: the `j`-th coordinate column of the finite-difference
Jacobian error reconstructs the intrinsic directional finite-difference error.
-/
#check (_root_.finiteDifferenceJacobianErrorColumn_eq_directional : ∀
    {n m : ℕ}
    {X : Type u} {Y : Type v}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (e : Module.Basis (Fin n) ℝ X)
    (u : Module.Basis (Fin m) ℝ Y)
    (F : X → Y)
    (x : X)
    (h : ℝ)
    (j : Fin n),
    u.equivFun.symm
        ((finiteDifferenceJacobianMatrix e u F x h - fderivMatrix e u F x).col j) =
      h⁻¹ • (F (x + h • e j) - F x) - fderiv ℝ F x (e j))

/- Source declaration `directionalFiniteDifferenceErrorBound`.
Helper for Chapter03 Theorem 3.4.1: the intrinsic forward-difference error along the basis
direction `e j` is controlled by the quadratic remainder estimate from Chapter 1.
-/
#check (_root_.finiteDifferenceDirectionalError_le : ∀
    {n : ℕ}
    {X : Type u} {Y : Type v}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (e : Module.Basis (Fin n) ℝ X)
    (D : Set X)
    (F : X → Y)
    (x : X)
    (h : ℝ)
    (γ : NNReal)
    (j : Fin n)
    (_hD_open : IsOpen D)
    (_hD_convex : Convex ℝ D)
    (_hx : x ∈ D)
    (_hF : DifferentiableOn ℝ F D)
    (_hLip : LipschitzOnWith γ (fderiv ℝ F) D)
    (_hunit : ‖e j‖ = 1)
    (_hstep : x + h • e j ∈ D)
    (_hh : h ≠ 0),
    ‖h⁻¹ • (F (x + h • e j) - F x) - fderiv ℝ F x (e j)‖ ≤ ((γ : ℝ) / 2) * |h|)

/- Source declaration `finiteDifferenceDirectionalError_le`.
Intrinsic directional bridge for Chapter03 Theorem 3.4.1 (1): the source-facing Jacobian
column estimate is the basis-free directional finite-difference error along `e j`.
-/
#check (_root_.finiteDifferenceDirectionalError_le : ∀
    {n : ℕ}
    {X : Type u} {Y : Type v}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (e : Module.Basis (Fin n) ℝ X)
    (D : Set X)
    (F : X → Y)
    (x : X)
    (h : ℝ)
    (γ : NNReal)
    (j : Fin n)
    (_hD_open : IsOpen D)
    (_hD_convex : Convex ℝ D)
    (_hx : x ∈ D)
    (_hF : DifferentiableOn ℝ F D)
    (_hLip : LipschitzOnWith γ (fderiv ℝ F) D)
    (_hunit : ‖e j‖ = 1)
    (_hstep : x + h • e j ∈ D)
    (_hh : h ≠ 0),
    ‖h⁻¹ • (F (x + h • e j) - F x) - fderiv ℝ F x (e j)‖ ≤ ((γ : ℝ) / 2) * |h|)

/- Chapter03 Theorem 3.4.1 (2): for the `ℓ₁` specialization
`F : L1Point = WithLp 1 (Fin n → ℝ) → L1Value = WithLp 1 (Fin m → ℝ)`, if the derivative is
`γ`-Lipschitz in the ambient `ℓ₁` geometry and every coordinate step stays in `D`, then the
forward finite-difference Jacobian error satisfies
`‖A - J(x)‖₁ ≤ ((γ : ℝ) / 2) * |h|`.
-/
#check (_root_.l1OpNorm_finiteDifferenceJacobianError_le : ∀
    {n m : ℕ}
    (D : Set (WithLp 1 (Fin n → ℝ)))
    (F : WithLp 1 (Fin n → ℝ) → WithLp 1 (Fin m → ℝ))
    (x : WithLp 1 (Fin n → ℝ))
    (h : ℝ)
    (γ : NNReal)
    (_hD_open : IsOpen D)
    (_hD_convex : Convex ℝ D)
    (_hx : x ∈ D)
    (_hF : DifferentiableOn ℝ F D)
    (_hLip : LipschitzOnWith γ (fderiv ℝ F) D)
    (_hstep : ∀ j : Fin n, x + h • (PiLp.basisFun 1 ℝ (Fin n)) j ∈ D)
    (_hh : h ≠ 0),
    Matrix.l1OpNorm (finiteDifferenceJacobianMatrix
        (PiLp.basisFun 1 ℝ (Fin n))
        (PiLp.basisFun 1 ℝ (Fin m))
        F x h -
      fderivMatrix
        (PiLp.basisFun 1 ℝ (Fin n))
        (PiLp.basisFun 1 ℝ (Fin m))
        F x) ≤
      ((γ : ℝ) / 2) * |h|)

/- OptimizationTheoryAndMethods_SunYuan_2006:Chap03/Theorem_3_4_1.lean
Chapter03 Theorem 3.4.1 (1): for `F : X → Y` on real normed spaces with chosen bases `e`
and `u`, if `fderiv ℝ F` is `γ`-Lipschitz on the open convex set `D`, then the `j`-th column of
the forward finite-difference Jacobian error, read back in the codomain basis `u`, has norm at
most `((γ : ℝ) / 2) * |h|` whenever `‖e j‖ = 1`.
-/
#check (_root_.finiteDifferenceJacobianColumnError_le : ∀
    {n m : ℕ}
    {X : Type u} {Y : Type v}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (e : Module.Basis (Fin n) ℝ X)
    (u : Module.Basis (Fin m) ℝ Y)
    (D : Set X)
    (F : X → Y)
    (x : X)
    (h : ℝ)
    (γ : NNReal)
    (j : Fin n)
    (_hD_open : IsOpen D)
    (_hD_convex : Convex ℝ D)
    (_hx : x ∈ D)
    (_hF : DifferentiableOn ℝ F D)
    (_hLip : LipschitzOnWith γ (fderiv ℝ F) D)
    (_hunit : ‖e j‖ = 1)
    (_hstep : x + h • e j ∈ D)
    (_hh : h ≠ 0),
    ‖u.equivFun.symm
        ((finiteDifferenceJacobianMatrix e u F x h - fderivMatrix e u F x).col j)‖ ≤
      ((γ : ℝ) / 2) * |h|)
