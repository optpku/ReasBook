/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter08.Corollary_8_2_9
import SunYuanOptimizationTheoryMethods.Chapter08.Definition_8_3_2
import SunYuanOptimizationTheoryMethods.Chapter08.Theorem_8_2_7
import SunYuanOptimizationTheoryMethods.Chapter08.Theorem_8_3_3
import SunYuanOptimizationTheoryMethods.Chapter09.Definition_9_1_extra_1
import Mathlib.Analysis.Calculus.AddTorsor.AffineMap
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.FDeriv.Affine
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Matrix.Hermitian
import Mathlib.Analysis.Normed.Module.FiniteDimension

noncomputable section

section Chapter09Theorem911

variable {n me mi : ℕ}

local notation "Point" => EuclideanSpace ℝ (Fin n)

open scoped BigOperators Gradient

namespace QuadraticProgram

/-- Helper for Chapter09 Theorem 9.1.1: transporting a Euclidean point to `Fin n → ℝ` and back
leaves it unchanged. -/
@[simp] theorem pointEquiv_toLp (x : Point) :
    WithLp.toLp 2 ((EuclideanSpace.equiv (Fin n) ℝ) x) = x := by
  exact WithLp.ofLp_toLp 2 x

/-- Helper for Chapter09 Theorem 9.1.1: the transported Chapter 8 objective is the source
quadratic form written with the Euclidean inner product. -/
theorem toConstrainedOptimizationProblem_objective_eq_inner
    (P : QuadraticProgram n me mi) :
    P.toConstrainedOptimizationProblem.objective =
      fun x : Fin n → ℝ =>
        (1 / 2 : ℝ) * inner ℝ (WithLp.toLp 2 x)
          (Matrix.toEuclideanLin P.G (WithLp.toLp 2 x)) +
        inner ℝ P.g (WithLp.toLp 2 x) := by
  -- Rewrite the transported objective coordinatewise into inner-product form.
  funext x
  change P.toStandardConstrainedOptimizationProblem.objective x = _
  rw [P.objectiveTransport_eq]
  congr 1
  · congr 1
    calc
      dotProduct x (P.G.mulVec x) = dotProduct (P.G.mulVec x) x := by
        rw [dotProduct_comm]
      _ = inner ℝ (WithLp.toLp 2 x)
            (Matrix.toEuclideanLin P.G (WithLp.toLp 2 x)) := by
              symm
              simpa [Matrix.toEuclideanLin, Matrix.toLpLin_apply] using
                (EuclideanSpace.inner_eq_star_dotProduct
                  (WithLp.toLp 2 x) (Matrix.toEuclideanLin P.G (WithLp.toLp 2 x)))
  · symm
    simpa [dotProduct_comm] using
      (EuclideanSpace.inner_eq_star_dotProduct P.g (WithLp.toLp 2 x))

/-- Helper for Chapter09 Theorem 9.1.1: the Euclidean objective transport is the same quadratic
form on Euclidean points. -/
theorem toConstrainedOptimizationProblem_euclideanObjective_eq
    (P : QuadraticProgram n me mi) (x : Point) :
    P.toConstrainedOptimizationProblem.euclideanObjective x =
      (1 / 2 : ℝ) * inner ℝ x (Matrix.toEuclideanLin P.G x) + inner ℝ P.g x := by
  -- Collapse the Chapter 8 Euclidean transport back to the original quadratic objective.
  calc
    P.toConstrainedOptimizationProblem.euclideanObjective x
        = P.objective (((EuclideanSpace.equiv (Fin n) ℝ).symm) ((EuclideanSpace.equiv (Fin n) ℝ) x)) := by
            rfl
    _ = P.objective x := by
          exact congrArg P.objective (WithLp.ofLp_toLp 2 x)
    _ = (1 / 2 : ℝ) * dotProduct x (P.G.mulVec x) + dotProduct P.g x := by
          rw [P.objective_eq]
    _ = (1 / 2 : ℝ) * inner ℝ x (Matrix.toEuclideanLin P.G x) + inner ℝ P.g x := by
          congr 1
          · congr 1
            calc
              dotProduct x (P.G.mulVec x) = dotProduct (P.G.mulVec x) x := by
                rw [dotProduct_comm]
              _ = inner ℝ x (Matrix.toEuclideanLin P.G x) := by
                    symm
                    simpa [Matrix.toEuclideanLin, Matrix.toLpLin_apply] using
                      (EuclideanSpace.inner_eq_star_dotProduct x (Matrix.toEuclideanLin P.G x))
          · symm
            simpa [dotProduct_comm] using
              (EuclideanSpace.inner_eq_star_dotProduct P.g x)

/-- Helper for Chapter09 Theorem 9.1.1: the quadratic core of the Euclidean objective has
Fréchet derivative `G x`. -/
theorem toConstrainedOptimizationProblem_objectiveQuadraticCore_hasFDerivAt
    (P : QuadraticProgram n me mi) (x : Point) :
    HasFDerivAt
      (fun y : Point ↦ (1 / 2 : ℝ) * inner ℝ y (Matrix.toEuclideanLin P.G y))
      (InnerProductSpace.toDual ℝ Point (Matrix.toEuclideanLin P.G x))
      x := by
  let T : Point →L[ℝ] Point := LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin P.G)
  have hHermitian : P.G.IsHermitian := by
    simpa [Matrix.isHermitian_iff_isSymm] using P.hG_symm
  have hSymmLin' : (Matrix.toEuclideanLin P.G).IsSymmetric := by
    exact (Matrix.isSymmetric_toEuclideanLin_iff (A := P.G)).2 hHermitian
  have hSymmLin : (T : Point →ₗ[ℝ] Point).IsSymmetric := by
    simpa [T] using hSymmLin'
  -- Differentiate the symmetric quadratic core at the canonical Euclidean operator.
  have hCore :
      HasStrictFDerivAt
        (fun y : Point ↦ T.reApplyInnerSelf y)
        (2 • innerSL ℝ (T x))
        x :=
    hSymmLin.hasStrictFDerivAt_reApplyInnerSelf x
  have hScaled :
      HasFDerivAt
        (fun y : Point ↦ (1 / 2 : ℝ) * T.reApplyInnerSelf y)
        ((1 / 2 : ℝ) • (2 • innerSL ℝ (T x)))
        x :=
    hCore.hasFDerivAt.const_mul (1 / 2 : ℝ)
  have hFun :
      (fun y : Point ↦ (1 / 2 : ℝ) * T.reApplyInnerSelf y) =
        (fun y : Point ↦ (1 / 2 : ℝ) * inner ℝ y (Matrix.toEuclideanLin P.G y)) := by
    funext y
    calc
      (1 / 2 : ℝ) * T.reApplyInnerSelf y
          = (1 / 2 : ℝ) * inner ℝ (T y) y := by
              simp [ContinuousLinearMap.reApplyInnerSelf_apply]
      _ = (1 / 2 : ℝ) * inner ℝ y (T y) := by
            rw [real_inner_comm]
      _ = (1 / 2 : ℝ) * inner ℝ y (Matrix.toEuclideanLin P.G y) := by
            simp [T]
  have hDeriv :
      ((1 / 2 : ℝ) • (2 • innerSL ℝ (T x))) =
        InnerProductSpace.toDual ℝ Point (Matrix.toEuclideanLin P.G x) := by
    ext y
    simp [T, InnerProductSpace.toDual_apply_apply]
  rw [hFun, hDeriv] at hScaled
  exact hScaled

/-- Helper for Chapter09 Theorem 9.1.1: the Euclidean objective gradient of the Chapter 8 bridge
is the source quadratic gradient `g + G x`. -/
theorem toConstrainedOptimizationProblem_objectiveHasGradientAt
    (P : QuadraticProgram n me mi) (x : Point) :
    HasGradientAt
      P.toConstrainedOptimizationProblem.euclideanObjective
      (P.g + Matrix.toEuclideanLin P.G x)
      x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hQuadratic := P.toConstrainedOptimizationProblem_objectiveQuadraticCore_hasFDerivAt x
  have hLinear :
      HasFDerivAt
        (fun y : Point ↦ inner ℝ P.g y)
        (InnerProductSpace.toDual ℝ Point P.g)
        x := by
    -- The linear term is already the continuous linear functional induced by `g`.
    exact (InnerProductSpace.toDual ℝ Point P.g).hasFDerivAt
  have hObjective :
      P.toConstrainedOptimizationProblem.euclideanObjective =
        (fun y : Point ↦ (1 / 2 : ℝ) * inner ℝ y (Matrix.toEuclideanLin P.G y)) +
          ((fun y : Point ↦ inner ℝ P.g y) + fun _ : Point ↦ 0) := by
    funext y
    rw [P.toConstrainedOptimizationProblem_euclideanObjective_eq]
    simp
  have hDeriv :
      InnerProductSpace.toDual ℝ Point (P.g + Matrix.toEuclideanLin P.G x) =
        InnerProductSpace.toDual ℝ Point (Matrix.toEuclideanLin P.G x) +
          (InnerProductSpace.toDual ℝ Point P.g + 0) := by
    ext y
    simp [InnerProductSpace.toDual_apply_apply, add_comm]
  rw [hObjective, hDeriv]
  exact hQuadratic.add (hLinear.add (hasFDerivAt_const (0 : ℝ) x))

/-- Helper for Chapter09 Theorem 9.1.1: the Chapter 8 Euclidean objective gradient of the
quadratic-program bridge is `g + G x`. -/
theorem toConstrainedOptimizationProblem_objectiveGradient_eq
    (P : QuadraticProgram n me mi) (x : Point) :
    gradient P.toConstrainedOptimizationProblem.euclideanObjective x =
      P.g + Matrix.toEuclideanLin P.G x := by
  -- Convert the explicit gradient witness into the canonical `gradient` owner.
  exact (P.toConstrainedOptimizationProblem_objectiveHasGradientAt x).gradient

/-- Helper for Chapter09 Theorem 9.1.1: the gradient of an equality-block constraint is the
corresponding equality row of `Aeq`. -/
theorem toConstrainedOptimizationProblem_eqConstraintGradient_eq
    (P : QuadraticProgram n me mi) (x : Point) (i : Fin me) :
    gradient
        (P.toConstrainedOptimizationProblem.euclideanConstraint (Fin.castAdd mi i))
        x =
      WithLp.toLp 2 (P.Aeq i) := by
  have hConstraint :
      P.toConstrainedOptimizationProblem.euclideanConstraint (Fin.castAdd mi i) =
        fun y : Point ↦ inner ℝ (WithLp.toLp 2 (P.Aeq i)) y - P.beq i := by
    -- Rewrite the transported equality constraint into the affine row residual.
    ext y
    calc
      P.toConstrainedOptimizationProblem.euclideanConstraint (Fin.castAdd mi i) y
          = P.standardConstraint (Fin.castAdd mi i)
              (((EuclideanSpace.equiv (Fin n) ℝ).symm) ((EuclideanSpace.equiv (Fin n) ℝ) y)) := by
              rfl
      _ = P.standardConstraint (Fin.castAdd mi i) y := by
            exact congrArg (P.standardConstraint (Fin.castAdd mi i)) (WithLp.ofLp_toLp 2 y)
      _ = (P.Aeq.mulVec y) i - P.beq i := P.standardConstraint_castAdd_eq i y
      _ = inner ℝ (WithLp.toLp 2 (P.Aeq i)) y - P.beq i := by
            congr 1
            calc
              (P.Aeq.mulVec y) i = P.Aeq i ⬝ᵥ y := by
                rfl
              _ = y ⬝ᵥ P.Aeq i := by
                rw [dotProduct_comm]
              _ = inner ℝ (WithLp.toLp 2 (P.Aeq i)) y := by
                symm
                simpa using
                  (EuclideanSpace.inner_eq_star_dotProduct (WithLp.toLp 2 (P.Aeq i)) y)
  -- Differentiate the affine row residual against arbitrary directions.
  apply ext_inner_left ℝ
  intro z
  calc
    inner ℝ z
        (gradient
          (P.toConstrainedOptimizationProblem.euclideanConstraint (Fin.castAdd mi i))
          x)
        = fderiv ℝ
            (P.toConstrainedOptimizationProblem.euclideanConstraint (Fin.castAdd mi i))
            x z := by
              simp [inner_gradient_right]
    _ = inner ℝ z (WithLp.toLp 2 (P.Aeq i)) := by
          rw [hConstraint]
          rw [fderiv_sub_const]
          change
            (fderiv ℝ (InnerProductSpace.toDual ℝ Point (WithLp.toLp 2 (P.Aeq i))) x) z =
              inner ℝ z (WithLp.toLp 2 (P.Aeq i))
          rw [(InnerProductSpace.toDual ℝ Point (WithLp.toLp 2 (P.Aeq i))).fderiv]
          rw [InnerProductSpace.toDual_apply_apply, real_inner_comm]

/-- Helper for Chapter09 Theorem 9.1.1: the gradient of an inequality-block constraint is the
corresponding inequality row of `Aineq`. -/
theorem toConstrainedOptimizationProblem_ineqConstraintGradient_eq
    (P : QuadraticProgram n me mi) (x : Point) (i : Fin mi) :
    gradient
        (P.toConstrainedOptimizationProblem.euclideanConstraint (Fin.natAdd me i))
        x =
      WithLp.toLp 2 (P.Aineq i) := by
  have hConstraint :
      P.toConstrainedOptimizationProblem.euclideanConstraint (Fin.natAdd me i) =
        fun y : Point ↦ inner ℝ (WithLp.toLp 2 (P.Aineq i)) y - P.bineq i := by
    -- Rewrite the transported inequality constraint into the affine row residual.
    ext y
    calc
      P.toConstrainedOptimizationProblem.euclideanConstraint (Fin.natAdd me i) y
          = P.standardConstraint (Fin.natAdd me i)
              (((EuclideanSpace.equiv (Fin n) ℝ).symm) ((EuclideanSpace.equiv (Fin n) ℝ) y)) := by
              rfl
      _ = P.standardConstraint (Fin.natAdd me i) y := by
            exact congrArg (P.standardConstraint (Fin.natAdd me i)) (WithLp.ofLp_toLp 2 y)
      _ = (P.Aineq.mulVec y) i - P.bineq i := P.standardConstraint_natAdd_eq i y
      _ = inner ℝ (WithLp.toLp 2 (P.Aineq i)) y - P.bineq i := by
            congr 1
            calc
              (P.Aineq.mulVec y) i = P.Aineq i ⬝ᵥ y := by
                rfl
              _ = y ⬝ᵥ P.Aineq i := by
                rw [dotProduct_comm]
              _ = inner ℝ (WithLp.toLp 2 (P.Aineq i)) y := by
                symm
                simpa using
                  (EuclideanSpace.inner_eq_star_dotProduct (WithLp.toLp 2 (P.Aineq i)) y)
  -- Differentiate the affine row residual against arbitrary directions.
  apply ext_inner_left ℝ
  intro z
  calc
    inner ℝ z
        (gradient
          (P.toConstrainedOptimizationProblem.euclideanConstraint (Fin.natAdd me i))
          x)
        = fderiv ℝ
            (P.toConstrainedOptimizationProblem.euclideanConstraint (Fin.natAdd me i))
            x z := by
              simp [inner_gradient_right]
    _ = inner ℝ z (WithLp.toLp 2 (P.Aineq i)) := by
          rw [hConstraint]
          rw [fderiv_sub_const]
          change
            (fderiv ℝ (InnerProductSpace.toDual ℝ Point (WithLp.toLp 2 (P.Aineq i))) x) z =
              inner ℝ z (WithLp.toLp 2 (P.Aineq i))
          rw [(InnerProductSpace.toDual ℝ Point (WithLp.toLp 2 (P.Aineq i))).fderiv]
          rw [InnerProductSpace.toDual_apply_apply, real_inner_comm]

/-- Helper for Chapter09 Theorem 9.1.1: the multiplier-weighted Chapter 8 constraint-gradient sum
is exactly the source matrix expression. -/
theorem toConstrainedOptimizationProblem_constraintGradientSum_eq
    (P : QuadraticProgram n me mi) (x : Point) (lamStar : Fin (me + mi) → ℝ) :
    ∑ i : Fin (me + mi),
        lamStar i • gradient (P.toConstrainedOptimizationProblem.euclideanConstraint i) x =
      WithLp.toLp 2
        (P.Aeq.transpose.mulVec (fun i : Fin me ↦ lamStar (Fin.castAdd mi i)) +
          P.Aineq.transpose.mulVec (fun i : Fin mi ↦ lamStar (Fin.natAdd me i))) := by
  have hSplit :
      ∑ i : Fin (me + mi),
          lamStar i • gradient (P.toConstrainedOptimizationProblem.euclideanConstraint i) x =
        ∑ s : Fin me ⊕ Fin mi,
          match s with
          | Sum.inl j => lamStar (Fin.castAdd mi j) • WithLp.toLp 2 (P.Aeq j)
          | Sum.inr j => lamStar (Fin.natAdd me j) • WithLp.toLp 2 (P.Aineq j) := by
    rw [← Equiv.sum_comp finSumFinEquiv]
    refine Finset.sum_congr rfl ?_
    intro s hs
    cases s with
    | inl j =>
        simpa using
          congrArg (fun v : Point ↦ lamStar (Fin.castAdd mi j) • v)
            (P.toConstrainedOptimizationProblem_eqConstraintGradient_eq x j)
    | inr j =>
        simpa using
          congrArg (fun v : Point ↦ lamStar (Fin.natAdd me j) • v)
            (P.toConstrainedOptimizationProblem_ineqConstraintGradient_eq x j)
  rw [hSplit]
  rw [show
    (∑ s : Fin me ⊕ Fin mi,
        match s with
        | Sum.inl j => lamStar (Fin.castAdd mi j) • WithLp.toLp 2 (P.Aeq j)
        | Sum.inr j => lamStar (Fin.natAdd me j) • WithLp.toLp 2 (P.Aineq j)) =
      (∑ j : Fin me, lamStar (Fin.castAdd mi j) • WithLp.toLp 2 (P.Aeq j)) +
        ∑ j : Fin mi, lamStar (Fin.natAdd me j) • WithLp.toLp 2 (P.Aineq j) by
      simp]
  -- Compare both sides coordinatewise using the matrix multiplication formula.
  ext k
  simp [Matrix.mulVec, dotProduct, mul_comm]

/-- Helper for Chapter09 Theorem 9.1.1: the Euclidean Lagrangian gradient is the source quadratic
gradient minus the multiplier-weighted constraint-row sum. -/
theorem toConstrainedOptimizationProblem_euclideanLagrangianGradient_eq
    (P : QuadraticProgram n me mi) (x : Point) (lamStar : Fin (me + mi) → ℝ) :
    gradient (P.toConstrainedOptimizationProblem.euclideanLagrangian lamStar) x =
      P.g + Matrix.toEuclideanLin P.G x -
        WithLp.toLp 2
          (P.Aeq.transpose.mulVec (fun i : Fin me ↦ lamStar (Fin.castAdd mi i)) +
            P.Aineq.transpose.mulVec (fun i : Fin mi ↦ lamStar (Fin.natAdd me i))) := by
  -- Normalize the generic Chapter 8 Lagrangian gradient at the Euclidean point `x`.
  let y : Fin n → ℝ := ((EuclideanSpace.equiv (Fin n) ℝ).symm) x
  have h_toLp :
      ContDiffAt ℝ 2 (WithLp.toLp 2 : (Fin n → ℝ) → Point) y := PiLp.contDiff_toLp.contDiffAt
  have h_mulVec :
      ContDiffAt ℝ 2
        (fun z : Fin n → ℝ ↦ Matrix.toEuclideanLin P.G (WithLp.toLp 2 z))
        y := by
    exact
      (LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin P.G)).contDiff.contDiffAt.comp _ h_toLp
  have h_quad :
      ContDiffAt ℝ 2
        (fun z : Fin n → ℝ ↦
          inner ℝ (WithLp.toLp 2 z) (Matrix.toEuclideanLin P.G (WithLp.toLp 2 z)))
        y :=
    h_toLp.inner ℝ h_mulVec
  have h_lin :
      ContDiffAt ℝ 2
        (fun z : Fin n → ℝ ↦ inner ℝ P.g (WithLp.toLp 2 z))
        y :=
    contDiffAt_const.inner ℝ h_toLp
  have hC2x :
      ContDiffAt ℝ 2 P.toConstrainedOptimizationProblem.objective
        ((EuclideanSpace.equiv (Fin n) ℝ) x) := by
    change ContDiffAt ℝ 2 P.toConstrainedOptimizationProblem.objective y
    rw [P.toConstrainedOptimizationProblem_objective_eq_inner]
    simpa [smul_eq_mul] using (contDiffAt_const.mul h_quad).add h_lin
  have h_objective :
      DifferentiableAt ℝ P.toConstrainedOptimizationProblem.objective ((EuclideanSpace.equiv (Fin n) ℝ) (WithLp.toLp 2 y)) := by
    simpa [y, pointEquiv_toLp x] using hC2x.differentiableAt (by norm_num)
  have h_constraintsX :
      P.toConstrainedOptimizationProblem.HasConstraintGradientsAt
        ((EuclideanSpace.equiv (Fin n) ℝ) x) := by
    intro i
    change DifferentiableAt ℝ (P.toStandardConstrainedOptimizationProblem.constraint i)
      ((EuclideanSpace.equiv (Fin n) ℝ) x)
    rcases P.standardConstraint_affine i with ⟨c, hc⟩
    let c' : (Fin n → ℝ) →ᴬ[ℝ] ℝ :=
      { toAffineMap := c
        cont := c.continuous_of_finiteDimensional }
    rw [hc]
    simpa [c'] using c'.differentiableAt
  have h_constraints :
      P.toConstrainedOptimizationProblem.HasConstraintGradientsAt
        ((EuclideanSpace.equiv (Fin n) ℝ) (WithLp.toLp 2 y)) := by
    simpa [y, pointEquiv_toLp x] using h_constraintsX
  have hgrad :=
    P.toConstrainedOptimizationProblem.gradient_euclideanLagrangian_eq_objective_sub_sum
      y lamStar h_objective h_constraints
  have hgrad' :
      gradient (P.toConstrainedOptimizationProblem.euclideanLagrangian lamStar) x =
        gradient P.toConstrainedOptimizationProblem.euclideanObjective x -
          ∑ i : Fin (me + mi),
            lamStar i • gradient (P.toConstrainedOptimizationProblem.euclideanConstraint i) x := by
    simpa [y, pointEquiv_toLp x] using hgrad
  rw [P.toConstrainedOptimizationProblem_objectiveGradient_eq x,
    P.toConstrainedOptimizationProblem_constraintGradientSum_eq x lamStar] at hgrad'
  exact hgrad'

/-- Helper for Chapter09 Theorem 9.1.1: transporting a feasible local minimum along the
coordinate equivalence gives the Chapter 8 local minimum input. -/
theorem localMinOn_toConstrainedOptimizationProblem
    (P : QuadraticProgram n me mi) (xStar : Point)
    (hxStar : xStar ∈ P.feasibleSet)
    (hLocalMin : IsLocalMinOn P.objective P.feasibleSet xStar) :
    IsLocalMinOn P.toConstrainedOptimizationProblem.objective
      P.toConstrainedOptimizationProblem.feasibleSet
      ((EuclideanSpace.equiv (Fin n) ℝ) xStar) := by
  have hsubset :
      P.toConstrainedOptimizationProblem.feasibleSet ⊆
        ((EuclideanSpace.equiv (Fin n) ℝ).symm) ⁻¹' P.feasibleSet := by
    intro x hx
    have hx' :
        (EuclideanSpace.equiv (Fin n) ℝ)
          (((EuclideanSpace.equiv (Fin n) ℝ).symm) x) ∈
            P.toConstrainedOptimizationProblem := by
      change x ∈ P.toConstrainedOptimizationProblem
      exact hx
    exact
      (P.mem_toConstrainedOptimizationProblem_iff
        (((EuclideanSpace.equiv (Fin n) ℝ).symm) x)).1 hx'
  have hbase :
      ((EuclideanSpace.equiv (Fin n) ℝ) xStar) ∈
        P.toConstrainedOptimizationProblem.feasibleSet :=
    (P.mem_toConstrainedOptimizationProblem_iff xStar).2 hxStar
  have hcomp := hLocalMin.comp_continuousOn
      (s := P.toConstrainedOptimizationProblem.feasibleSet)
      (g := (EuclideanSpace.equiv (Fin n) ℝ).symm)
      hsubset
      (EuclideanSpace.equiv (Fin n) ℝ).symm.continuous.continuousOn
      hbase
  -- Normalize the Euclidean-space base point spelling expected by the bridge owner.
  change IsLocalMinOn (P.objective ∘ (EuclideanSpace.equiv (Fin n) ℝ).symm)
    P.toConstrainedOptimizationProblem.feasibleSet xStar.ofLp
  exact hcomp

/-- Helper for Chapter09 Theorem 9.1.1: every active affine residual stays exactly `t` times its
linearized pairing along a ray from `xStar`. -/
theorem constraint_eq_smul_linearizedPairing_of_mem_activeConstraint
    (P : QuadraticProgram n me mi) (xStar : Point)
    (hxStar : xStar ∈ P.feasibleSet)
    {i : Fin (me + mi)}
    (hi :
      i ∈ P.toConstrainedOptimizationProblem.activeConstraintIndexSet
        ((EuclideanSpace.equiv (Fin n) ℝ) xStar))
    (t : ℝ) (d : Fin n → ℝ) :
    P.toConstrainedOptimizationProblem.constraint i
        (((EuclideanSpace.equiv (Fin n) ℝ) xStar) + t • d) =
      t *
        P.toConstrainedOptimizationProblem.linearizedConstraintPairing
          ((EuclideanSpace.equiv (Fin n) ℝ) xStar) d i := by
  let x0 : Fin n → ℝ := (EuclideanSpace.equiv (Fin n) ℝ) xStar
  rcases P.standardConstraint_affine i with ⟨c, hc⟩
  let c' : (Fin n → ℝ) →ᴬ[ℝ] ℝ :=
    { toAffineMap := c
      cont := c.continuous_of_finiteDimensional }
  have hc' : P.toConstrainedOptimizationProblem.constraint i = c := by
    change P.toStandardConstrainedOptimizationProblem.constraint i = c
    exact hc
  have hbase : c x0 = 0 := by
    have hmem : x0 ∈ P.toConstrainedOptimizationProblem :=
      (P.mem_toConstrainedOptimizationProblem_iff xStar).2 hxStar
    rcases (P.toConstrainedOptimizationProblem.mem_activeConstraintIndexSet_iff x0 i).1 hi with
      hiEq | hiIneq
    · rw [← hc']
      exact ((P.toConstrainedOptimizationProblem.mem_iff _).1 hmem).1 i hiEq
    · rw [← hc']
      exact hiIneq.2
  have hderiv :
      fderiv ℝ (P.toConstrainedOptimizationProblem.constraint i) x0 = c'.contLinear := by
    rw [hc']
    simpa [c'] using c'.fderiv (x := x0)
  -- Expand the affine map along the ray and identify the derivative with the linearized pairing.
  calc
    P.toConstrainedOptimizationProblem.constraint i (x0 + t • d)
        = c (x0 + t • d) := by
            rw [hc']
    _ = c x0 + c.linear (t • d) := by
          simpa [x0, add_comm, add_left_comm, add_assoc] using c.map_vadd x0 (t • d)
    _ = t * c.linear d := by
          simp [hbase]
    _ = t * c'.contLinear d := by
          rfl
    _ = t * P.toConstrainedOptimizationProblem.linearizedConstraintPairing x0 d i := by
          rw [P.toConstrainedOptimizationProblem.linearizedConstraintPairing_eq x0 d i]
          simp [hderiv]

/-- Helper for Chapter09 Theorem 9.1.1: every nonzero linearized feasible direction of the
affine Chapter 8 bridge is an actual feasible direction. -/
theorem isFeasibleDirectionAt_of_mem_linearizedFeasibleDirectionSet_of_ne
    (P : QuadraticProgram n me mi) (xStar : Point)
    (hxStar : xStar ∈ P.feasibleSet)
    (d : Fin n → ℝ)
    (hd :
      d ∈ P.toConstrainedOptimizationProblem.linearizedFeasibleDirectionSet
        ((EuclideanSpace.equiv (Fin n) ℝ) xStar))
    (hd_ne : d ≠ 0) :
    IsFeasibleDirectionAt P.toConstrainedOptimizationProblem.feasibleSet
      ((EuclideanSpace.equiv (Fin n) ℝ) xStar) d := by
  let problem := P.toConstrainedOptimizationProblem
  let x0 : Fin n → ℝ := (EuclideanSpace.equiv (Fin n) ℝ) xStar
  have hx0 : x0 ∈ problem := (P.mem_toConstrainedOptimizationProblem_iff xStar).2 hxStar
  have h_constraints : problem.HasConstraintGradientsAt x0 := by
    intro i
    change DifferentiableAt ℝ (P.toStandardConstrainedOptimizationProblem.constraint i) x0
    rcases P.standardConstraint_affine i with ⟨c, hc⟩
    let c' : (Fin n → ℝ) →ᴬ[ℝ] ℝ :=
      { toAffineMap := c
        cont := c.continuous_of_finiteDimensional }
    rw [hc]
    simpa [c'] using c'.differentiableAt
  rw [problem.mem_linearizedFeasibleDirectionSet_iff_explicit] at hd
  rcases hd with ⟨_, _, h_eq, h_activeIneq⟩
  classical
  have h_radius :
      ∀ i : Fin (me + mi),
        i ∈ problem.ineqIndices →
          i ∉ problem.activeConstraintIndexSet x0 →
            ∃ δi > 0, ∀ t ∈ Set.Icc (0 : ℝ) δi,
              0 ≤ problem.constraint i (x0 + t • d) := by
    intro i hi hi_not_active
    exact problem.inactiveIneq_nonneg_on_small_segment x0 d hx0 h_constraints hi hi_not_active
  let inactive : Finset (Fin (me + mi)) :=
    Finset.univ.filter (fun i ↦ i ∈ problem.ineqIndices ∧ i ∉ problem.activeConstraintIndexSet x0)
  let radius : Fin (me + mi) → ℝ := fun i ↦
    if h : i ∈ problem.ineqIndices ∧ i ∉ problem.activeConstraintIndexSet x0 then
      Classical.choose (h_radius i h.1 h.2)
    else
      1
  let radii : Finset ℝ := insert 1 (inactive.image radius)
  let δ : ℝ := radii.min' (by simp [radii])
  have hradius_pos : ∀ i : Fin (me + mi), 0 < radius i := by
    intro i
    by_cases hi : i ∈ problem.ineqIndices ∧ i ∉ problem.activeConstraintIndexSet x0
    · simpa [radius, hi] using (Classical.choose_spec (h_radius i hi.1 hi.2)).1
    · simp [radius, hi]
  have hradius_mem :
      ∀ {i : Fin (me + mi)}, i ∈ problem.ineqIndices →
        i ∉ problem.activeConstraintIndexSet x0 →
          ∀ {t : ℝ}, t ∈ Set.Icc (0 : ℝ) (radius i) →
            0 ≤ problem.constraint i (x0 + t • d) := by
    intro i hi hi_not_active t ht
    have hi' : i ∈ problem.ineqIndices ∧ i ∉ problem.activeConstraintIndexSet x0 :=
      ⟨hi, hi_not_active⟩
    have ht' : t ∈ Set.Icc (0 : ℝ) (Classical.choose (h_radius i hi hi_not_active)) := by
      simpa [radius, hi'] using ht
    exact (Classical.choose_spec (h_radius i hi hi_not_active)).2 t ht'
  have hδ_pos : 0 < δ := by
    rw [show δ = radii.min' (by simp [radii]) by rfl, Finset.lt_min'_iff]
    intro y hy
    rcases Finset.mem_insert.1 hy with rfl | hy
    · norm_num
    · rcases Finset.mem_image.1 hy with ⟨i, hi_mem, rfl⟩
      exact hradius_pos i
  refine ⟨hd_ne, ⟨δ, hδ_pos, ?_⟩⟩
  intro t ht
  -- Check the equality and inequality constraints separately on the short feasible ray.
  rw [problem.feasibleSet_eq_setOf_mem, Set.mem_setOf_eq, problem.mem_iff]
  constructor
  · intro i hi_eq
    have hi_active : i ∈ problem.activeConstraintIndexSet x0 :=
      (problem.mem_activeConstraintIndexSet_iff x0 i).2 (Or.inl hi_eq)
    rw [P.constraint_eq_smul_linearizedPairing_of_mem_activeConstraint xStar hxStar hi_active t d]
    rw [h_eq i hi_eq, mul_zero]
  · intro i hi_ineq
    by_cases hi_active : i ∈ problem.activeConstraintIndexSet x0
    · have hi_not_eq : i ∉ problem.eqIndices := by
        have hdisj : Disjoint problem.eqIndices problem.ineqIndices := by
          simpa [ConstrainedOptimizationProblem.eqIndices, ConstrainedOptimizationProblem.ineqIndices] using
            problem.eqIndices_disjoint_ineqIndices
        exact Set.disjoint_right.mp hdisj hi_ineq
      have hi_activeIneq : i ∈ problem.activeIneqIndexSet x0 := by
        rcases (problem.mem_activeConstraintIndexSet_iff x0 i).1 hi_active with hi_eq | hi'
        · exact False.elim (hi_not_eq hi_eq)
        · exact hi'
      rw [P.constraint_eq_smul_linearizedPairing_of_mem_activeConstraint xStar hxStar hi_active t d]
      exact mul_nonneg ht.1 (h_activeIneq i hi_activeIneq)
    · have hi_mem : i ∈ inactive := by
        exact Finset.mem_filter.2 ⟨Finset.mem_univ i, hi_ineq, hi_active⟩
      have hδ_le : δ ≤ radius i := by
        exact Finset.min'_le radii (radius i) <|
          Finset.mem_insert.2 <| Or.inr <| Finset.mem_image.2 ⟨i, hi_mem, rfl⟩
      exact hradius_mem hi_ineq hi_active ⟨ht.1, le_trans ht.2 hδ_le⟩

/-- The quadratic-program objective transport is differentiable at every point of the Chapter 8
bridge problem. -/
theorem toConstrainedOptimizationProblem_differentiableAt_objective
    (P : QuadraticProgram n me mi) (xStar : Point) :
    DifferentiableAt ℝ P.toConstrainedOptimizationProblem.objective
      ((EuclideanSpace.equiv (Fin n) ℝ) xStar) := by
  -- First prove `C²` regularity in normalized inner-product form, then drop to differentiability.
  rw [P.toConstrainedOptimizationProblem_objective_eq_inner]
  have h_toLp :
      ContDiffAt ℝ 2 (WithLp.toLp 2 : (Fin n → ℝ) → Point)
        ((EuclideanSpace.equiv (Fin n) ℝ) xStar) :=
    PiLp.contDiff_toLp.contDiffAt
  have h_mulVec :
      ContDiffAt ℝ 2
        (fun x : Fin n → ℝ ↦ Matrix.toEuclideanLin P.G (WithLp.toLp 2 x))
        ((EuclideanSpace.equiv (Fin n) ℝ) xStar) := by
    exact
      (LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin P.G)).contDiff.contDiffAt.comp _ h_toLp
  have h_quad :
      ContDiffAt ℝ 2
        (fun x : Fin n → ℝ ↦
          inner ℝ (WithLp.toLp 2 x) (Matrix.toEuclideanLin P.G (WithLp.toLp 2 x)))
        ((EuclideanSpace.equiv (Fin n) ℝ) xStar) :=
    h_toLp.inner ℝ h_mulVec
  have h_lin :
      ContDiffAt ℝ 2
        (fun x : Fin n → ℝ ↦ inner ℝ P.g (WithLp.toLp 2 x))
        ((EuclideanSpace.equiv (Fin n) ℝ) xStar) :=
    contDiffAt_const.inner ℝ h_toLp
  have hC2 :
      ContDiffAt ℝ 2
        (fun x : Fin n → ℝ ↦
          (1 / 2 : ℝ) * inner ℝ (WithLp.toLp 2 x) (Matrix.toEuclideanLin P.G (WithLp.toLp 2 x)) +
            inner ℝ P.g (WithLp.toLp 2 x))
        ((EuclideanSpace.equiv (Fin n) ℝ) xStar) := by
    simpa [smul_eq_mul] using (contDiffAt_const.mul h_quad).add h_lin
  exact hC2.differentiableAt (by norm_num)

/-- Every transported quadratic-program constraint is differentiable at every point of the
Chapter 8 bridge problem. -/
theorem toConstrainedOptimizationProblem_hasConstraintGradientsAt
    (P : QuadraticProgram n me mi) (xStar : Point) :
    P.toConstrainedOptimizationProblem.HasConstraintGradientsAt
      ((EuclideanSpace.equiv (Fin n) ℝ) xStar) := by
  intro i
  -- Each transported constraint is affine, hence differentiable.
  change DifferentiableAt ℝ (P.toStandardConstrainedOptimizationProblem.constraint i) _
  rcases P.standardConstraint_affine i with ⟨c, hc⟩
  let c' : (Fin n → ℝ) →ᴬ[ℝ] ℝ :=
    { toAffineMap := c
      cont := c.continuous_of_finiteDimensional }
  rw [hc]
  simpa [c'] using c'.differentiableAt

/-- The quadratic-program objective transport is `C²` at every point of the Chapter 8 bridge
problem. -/
theorem toConstrainedOptimizationProblem_contDiffAt_objective
    (P : QuadraticProgram n me mi) (xStar : Point) :
    ContDiffAt ℝ 2 P.toConstrainedOptimizationProblem.objective
      ((EuclideanSpace.equiv (Fin n) ℝ) xStar) := by
  rw [P.toConstrainedOptimizationProblem_objective_eq_inner]
  have h_toLp :
      ContDiffAt ℝ 2 (WithLp.toLp 2 : (Fin n → ℝ) → Point)
        ((EuclideanSpace.equiv (Fin n) ℝ) xStar) :=
    PiLp.contDiff_toLp.contDiffAt
  have h_mulVec :
      ContDiffAt ℝ 2
        (fun x : Fin n → ℝ ↦ Matrix.toEuclideanLin P.G (WithLp.toLp 2 x))
        ((EuclideanSpace.equiv (Fin n) ℝ) xStar) := by
    exact
      (LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin P.G)).contDiff.contDiffAt.comp _ h_toLp
  have h_quad :
      ContDiffAt ℝ 2
        (fun x : Fin n → ℝ ↦
          inner ℝ (WithLp.toLp 2 x) (Matrix.toEuclideanLin P.G (WithLp.toLp 2 x)))
        ((EuclideanSpace.equiv (Fin n) ℝ) xStar) :=
    h_toLp.inner ℝ h_mulVec
  have h_lin :
      ContDiffAt ℝ 2
        (fun x : Fin n → ℝ ↦ inner ℝ P.g (WithLp.toLp 2 x))
        ((EuclideanSpace.equiv (Fin n) ℝ) xStar) :=
    contDiffAt_const.inner ℝ h_toLp
  -- The normalized quadratic and linear parts are both `C²`.
  simpa [smul_eq_mul] using (contDiffAt_const.mul h_quad).add h_lin

/-- Every transported quadratic-program constraint is `C²` at every point of the Chapter 8
bridge problem. -/
theorem toConstrainedOptimizationProblem_contDiffAt_constraint
    (P : QuadraticProgram n me mi) (xStar : Point) :
    ∀ i : Fin (me + mi),
      ContDiffAt ℝ 2 (P.toConstrainedOptimizationProblem.constraint i)
        ((EuclideanSpace.equiv (Fin n) ℝ) xStar) := by
  intro i
  -- Each transported constraint is a continuous affine map, hence smooth.
  change ContDiffAt ℝ 2 (P.toStandardConstrainedOptimizationProblem.constraint i) _
  rcases P.standardConstraint_affine i with ⟨c, hc⟩
  let c' : (Fin n → ℝ) →ᴬ[ℝ] ℝ :=
    { toAffineMap := c
      cont := c.continuous_of_finiteDimensional }
  rw [hc]
  simpa [c'] using c'.contDiff.contDiffAt

/-- The Chapter 8 constraint qualification is automatic for the affine-constraint bridge of a
quadratic program. -/
theorem toConstrainedOptimizationProblem_constraintQualificationAt
    (P : QuadraticProgram n me mi) (xStar : Point)
    (hxStar : xStar ∈ P.feasibleSet) :
    P.toConstrainedOptimizationProblem.ConstraintQualificationAt
      ((EuclideanSpace.equiv (Fin n) ℝ) xStar) := by
  let problem := P.toConstrainedOptimizationProblem
  let x0 : Fin n → ℝ := (EuclideanSpace.equiv (Fin n) ℝ) xStar
  have hx0 : x0 ∈ problem := (P.mem_toConstrainedOptimizationProblem_iff xStar).2 hxStar
  have h_constraints := P.toConstrainedOptimizationProblem_hasConstraintGradientsAt xStar
  rw [problem.constraintQualificationAt_iff]
  ext d
  constructor
  · intro hd
    -- The forward inclusion is the standard Chapter 8 tangent-to-linearized bridge.
    exact
      sequentialFeasibleDirections_subset_linearizedFeasibleDirectionSet
        problem x0 hx0 (h_constraints.hasActiveConstraintGradientsAt) hd
  · intro hd
    by_cases hd_zero : d = 0
    · subst d
      -- The zero direction is always realized by the constant feasible sequence.
      exact
        (mem_posTangentConeAt_iff_exists_seq_pos).2
          ⟨fun _ ↦ (0 : Fin n → ℝ), fun k ↦ 1 / ((k : ℝ) + 1), by
              intro k
              positivity, by
              intro k
              simpa [problem.feasibleSet_eq_setOf_mem, smul_zero] using hx0, by
              exact tendsto_const_nhds, by
              exact tendsto_one_div_add_atTop_nhds_zero_nat⟩
    · exact
        (P.isFeasibleDirectionAt_of_mem_linearizedFeasibleDirectionSet_of_ne
          xStar hxStar d hd hd_zero).mem_posTangentConeAt

/-- For quadratic programs, the Chapter 8 Lagrangian Hessian quadratic form is exactly the
source matrix quadratic form `dᵀ G d`. -/
theorem toConstrainedOptimizationProblem_lagrangianHessianQuadratic_eq
    (P : QuadraticProgram n me mi) (xStar : Point) (lamStar : Fin (me + mi) → ℝ) (d : Point) :
    P.toConstrainedOptimizationProblem.lagrangianHessianQuadratic
        ((EuclideanSpace.equiv (Fin n) ℝ) xStar) lamStar
        ((EuclideanSpace.equiv (Fin n) ℝ) d) =
      inner ℝ d (Matrix.toEuclideanLin P.G d) := by
  let gradConst : Point :=
    WithLp.toLp 2
      (P.Aeq.transpose.mulVec (fun i : Fin me ↦ lamStar (Fin.castAdd mi i)) +
        P.Aineq.transpose.mulVec (fun i : Fin mi ↦ lamStar (Fin.natAdd me i)))
  have hgrad :
      gradient (P.toConstrainedOptimizationProblem.euclideanLagrangian lamStar) =
        fun x : Point ↦ P.g + Matrix.toEuclideanLin P.G x - gradConst := by
    funext x
    simpa [gradConst] using P.toConstrainedOptimizationProblem_euclideanLagrangianGradient_eq x lamStar
  let T : Point →L[ℝ] Point := LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin P.G)
  have hderiv :
      fderiv ℝ (gradient (P.toConstrainedOptimizationProblem.euclideanLagrangian lamStar)) xStar = T := by
    rw [hgrad]
    change fderiv ℝ (fun x : Point ↦ P.g + T x - gradConst) xStar = T
    simpa [T] using (((T.hasFDerivAt).const_add P.g).sub_const gradConst).fderiv
  -- Differentiate the affine-plus-quadratic gradient formula once more.
  simpa [ConstrainedOptimizationProblem.lagrangianHessianQuadratic,
    ConstrainedOptimizationProblem.lagrangianHessianAt, hderiv, T]

/-- The Chapter 9 second-order necessary condition for `P` at `(xStar, lamStar)`, kept as a thin
source-facing bridge over the Chapter 8 owner
`P.toConstrainedOptimizationProblem.linearizedNullConstraintDirections`. -/
abbrev HasSecondOrderNecessaryCondition
    (P : QuadraticProgram n me mi) (xStar : Point) (lamStar : Fin (me + mi) → ℝ) : Prop :=
  ∀ d : Point,
    (EuclideanSpace.equiv (Fin n) ℝ d) ∈
      P.toConstrainedOptimizationProblem.linearizedNullConstraintDirections
        ((EuclideanSpace.equiv (Fin n) ℝ) xStar) lamStar →
      0 ≤ inner ℝ d (Matrix.toEuclideanLin P.G d)

/-- Unfolding `P.HasSecondOrderNecessaryCondition xStar lamStar` gives the quadratic-form
nonnegativity condition on the Chapter 8 null-constraint directions. -/
theorem hasSecondOrderNecessaryCondition_iff
    (P : QuadraticProgram n me mi) (xStar : Point) (lamStar : Fin (me + mi) → ℝ) :
    P.HasSecondOrderNecessaryCondition xStar lamStar ↔
      ∀ d : Point,
        (EuclideanSpace.equiv (Fin n) ℝ d) ∈
          P.toConstrainedOptimizationProblem.linearizedNullConstraintDirections
            ((EuclideanSpace.equiv (Fin n) ℝ) xStar) lamStar →
          0 ≤ inner ℝ d (Matrix.toEuclideanLin P.G d) :=
  Iff.rfl

/-- The source quadratic-form condition is exactly the Chapter 8 Lagrangian-Hessian
nonnegativity condition after transporting the quadratic program to
`P.toConstrainedOptimizationProblem`. -/
theorem hasSecondOrderNecessaryCondition_iff_lagrangianHessianQuadratic_nonneg
    (P : QuadraticProgram n me mi) (xStar : Point) (lamStar : Fin (me + mi) → ℝ) :
    P.HasSecondOrderNecessaryCondition xStar lamStar ↔
      ∀ d : Point,
        (EuclideanSpace.equiv (Fin n) ℝ d) ∈
          P.toConstrainedOptimizationProblem.linearizedNullConstraintDirections
            ((EuclideanSpace.equiv (Fin n) ℝ) xStar) lamStar →
          0 ≤
            P.toConstrainedOptimizationProblem.lagrangianHessianQuadratic
              ((EuclideanSpace.equiv (Fin n) ℝ) xStar) lamStar
              ((EuclideanSpace.equiv (Fin n) ℝ) d) := by
  constructor
  · intro h d hd
    simpa [P.toConstrainedOptimizationProblem_lagrangianHessianQuadratic_eq xStar lamStar d]
      using h d hd
  · intro h d hd
    simpa [P.toConstrainedOptimizationProblem_lagrangianHessianQuadratic_eq xStar lamStar d]
      using h d hd

/-- Chapter09 Theorem 9.1.1: if `xStar` is a feasible local minimizer of the quadratic program
`P`, then there exists a multiplier vector `λ*` for the associated constrained optimization
problem such that `(xStar, λ*)` satisfies the Chapter 8 KKT conditions and `dᵀ G d ≥ 0` on the
Chapter 8 set
`P.toConstrainedOptimizationProblem.linearizedNullConstraintDirections
((EuclideanSpace.equiv (Fin n) ℝ) xStar) λ*`,
which is the source critical cone `G(xStar, λ*)` for the quadratic program. -/
theorem exists_isKKTPoint_with_secondOrderNecessaryCondition
    (P : QuadraticProgram n me mi) (xStar : Point)
    (hxStar : xStar ∈ P.feasibleSet)
    (hLocalMin : IsLocalMinOn P.objective P.feasibleSet xStar) :
    ∃ lamStar : Fin (me + mi) → ℝ,
      P.toConstrainedOptimizationProblem.IsKKTPoint
          ((EuclideanSpace.equiv (Fin n) ℝ) xStar) lamStar ∧
        P.HasSecondOrderNecessaryCondition xStar lamStar := by
  let problem := P.toConstrainedOptimizationProblem
  let x0 : Fin n → ℝ := (EuclideanSpace.equiv (Fin n) ℝ) xStar
  have hx0 : x0 ∈ problem := (P.mem_toConstrainedOptimizationProblem_iff xStar).2 hxStar
  have hLocalMin' := P.localMinOn_toConstrainedOptimizationProblem xStar hxStar hLocalMin
  have hObjDiff := P.toConstrainedOptimizationProblem_differentiableAt_objective xStar
  have hConstrDiff := P.toConstrainedOptimizationProblem_hasConstraintGradientsAt xStar
  have hObjC2 := P.toConstrainedOptimizationProblem_contDiffAt_objective xStar
  have hConstrC2 := P.toConstrainedOptimizationProblem_contDiffAt_constraint xStar
  have hCQ := P.toConstrainedOptimizationProblem_constraintQualificationAt xStar hxStar
  rcases
      exists_isKKTPoint_of_isLocalMinOn_of_constraintQualificationAt
        problem
        x0 hx0 hLocalMin' hObjDiff hConstrDiff hCQ with
    ⟨lamStar, hKKT⟩
  refine ⟨lamStar, hKKT, ?_⟩
  rw [P.hasSecondOrderNecessaryCondition_iff_lagrangianHessianQuadratic_nonneg]
  intro d hd
  have hSG :
      problem.sequentialNullConstraintDirections x0 lamStar =
        problem.linearizedNullConstraintDirections x0 lamStar := by
    ext u
    constructor
    · intro hu
      exact
        problem.sequentialNullDirections_subset_linearizedNullDirections
          x0 lamStar (hConstrDiff.hasActiveConstraintGradientsAt) hu
    · intro hu
      -- The affine constraint family lets every linearized null direction serve as its own
      -- sequential witness.
      have hxStar' : xStar ∈ P.feasibleSet :=
        (P.mem_toConstrainedOptimizationProblem_iff xStar).1 hKKT.feasible
      rcases (problem.mem_linearizedNullConstraintDirections_iff x0 lamStar u).1 hu with
        ⟨hu_linearized, hu_ne, hu_pos⟩
      have hfd :=
        P.isFeasibleDirectionAt_of_mem_linearizedFeasibleDirectionSet_of_ne
          xStar hxStar' u hu_linearized hu_ne
      rcases hfd.small_segment_mem with ⟨δ, hδ_pos, hsmall⟩
      refine (problem.mem_sequentialNullConstraintDirections_iff x0 u lamStar).2 ?_
      refine
        { isKKTPoint := hKKT
          nonzero := hu_ne
          exists_sequences := ?_ }
      refine ⟨fun _ ↦ u, fun k ↦ δ * (1 / ((k : ℝ) + 1)), ?_⟩
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · intro k
        positivity
      · intro k
        have hk_inv_le : 1 / ((k : ℝ) + 1) ≤ 1 := by
          have hk_one_le : (1 : ℝ) ≤ (k : ℝ) + 1 := by
            have hk_nonneg : (0 : ℝ) ≤ (k : ℝ) := by
              exact_mod_cast Nat.zero_le k
            linarith
          simpa using
            (one_div_le_one_div_of_le (show (0 : ℝ) < 1 by positivity) hk_one_le)
        have hk_mem : δ * (1 / ((k : ℝ) + 1)) ∈ Set.Icc (0 : ℝ) δ := by
          constructor
          · positivity
          · have hmul_le := mul_le_mul_of_nonneg_left hk_inv_le hδ_pos.le
            simpa using hmul_le
        exact hsmall _ hk_mem
      · intro k i hi
        rcases (problem.mem_linearizedFeasibleDirectionSet_iff_explicit x0 u).1 hu_linearized with
          ⟨_, _, hu_eq, _⟩
        rcases hi with hiEq | hiPos
        · have hi_active : i ∈ problem.activeConstraintIndexSet x0 :=
            (problem.mem_activeConstraintIndexSet_iff x0 i).2 (Or.inl hiEq)
          rw [P.constraint_eq_smul_linearizedPairing_of_mem_activeConstraint xStar hxStar' hi_active _ u]
          rw [hu_eq i hiEq, mul_zero]
        · have hi_active :
            i ∈ problem.activeConstraintIndexSet x0 := by
              exact
                (problem.mem_activeConstraintIndexSet_iff x0 i).2 <|
                  Or.inr ((problem.mem_positiveActiveIneqIndexSet_iff x0 lamStar i).1 hiPos).1
          rw [P.constraint_eq_smul_linearizedPairing_of_mem_activeConstraint xStar hxStar' hi_active _ u]
          rw [hu_pos i hiPos, mul_zero]
      · simpa using tendsto_const_nhds
      · simpa [mul_comm] using
          ((tendsto_const_nhds :
              Filter.Tendsto (fun _ : ℕ ↦ δ) Filter.atTop (nhds δ)).mul
            tendsto_one_div_add_atTop_nhds_zero_nat)
  have hSecondOrder :
      0 ≤
        P.toConstrainedOptimizationProblem.lagrangianHessianQuadratic
          ((EuclideanSpace.equiv (Fin n) ℝ) xStar) lamStar
          ((EuclideanSpace.equiv (Fin n) ℝ) d) :=
    P.toConstrainedOptimizationProblem.secondOrderNecessaryCondition_on_linearizedNullConstraintDirections
      x0 ((EuclideanSpace.equiv (Fin n) ℝ) d) lamStar
      hLocalMin' hObjC2 hConstrC2 hCQ hKKT hSG hd
  simpa [P.toConstrainedOptimizationProblem_lagrangianHessianQuadratic_eq xStar lamStar d] using
    hSecondOrder

end QuadraticProgram

end Chapter09Theorem911
