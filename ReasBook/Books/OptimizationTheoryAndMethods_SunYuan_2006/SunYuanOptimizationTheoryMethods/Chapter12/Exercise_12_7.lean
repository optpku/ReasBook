/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Real.Basic
import Mathlib.Order.Filter.Basic
import SunYuanOptimizationTheoryMethods.Chapter12.EqualityConstrainedProblem

open Filter

section

local notation "Point" => LagrangeNewtonPoint 2
local notation "Multiplier" => LagrangeNewtonMultiplier 1
local notation "Reduced" => LagrangeNewtonPoint 1

/-- Helper for Chapter12 Exercise 12.7: a reduced-space map `Z` is reduced-null for `A`
when it parametrizes `ker(Aᵀ)` in the same source-facing sense used in Chapter 12. -/
structure Exercise127IsReducedNullMap
    (A : Multiplier →L[ℝ] Point) (Z : Reduced →L[ℝ] Point) : Prop where
  mem_ker : ∀ u : Reduced, A.adjoint (Z u) = 0
  eq_apply : ∀ p : Point, A.adjoint p = 0 → ∃ u : Reduced, Z u = p

/-- Helper for Chapter12 Exercise 12.7: a direction `d_k` is a reduced-Hessian step when
the reduced-null owner and the two Chapter 12 linearized equations all hold. -/
structure Exercise127IsReducedHessianStep
    (gk : Point) (Ak : Multiplier →L[ℝ] Point) (ck : Multiplier)
    (Bk : Reduced →L[ℝ] Reduced) (Zk : Reduced →L[ℝ] Point) (dk : Point) : Prop where
  reducedNullMap : Exercise127IsReducedNullMap Ak Zk
  reduced_eq : Bk (Zk.adjoint dk) = -(Zk.adjoint gk)
  constraint_eq : Ak.adjoint dk = -ck

local notation "IsReducedNullMap" => Exercise127IsReducedNullMap
local notation "IsReducedHessianStep" => Exercise127IsReducedHessianStep

-- Domain sampling for this refine pass:
-- * primary domain: Chapter 12 reduced-Hessian iterations for equality-constrained problems;
-- * sampled owner declarations:
--   `EqualityConstrainedProblem.constraintVector`,
--   `EqualityConstrainedProblem.constraintGradientMatrix`,
--   the single-constraint companion pattern from `Exercise_12_5`,
--   the source-facing reduced-Hessian step owners recreated locally in this file,
--   `HasSuperlinearlyConvergentStep` from `Definition_12_3_extra_1`,
--   and mathlib's `=O[atTop]`;
-- * source-facing layer kept here: the concrete Exercise 12.7 objective, scalar constraint,
--   its denominator-safe domain, the iterate recursion, and the one-fast-one-slow convergence
--   conclusion;
-- * core/canonical layer reused here: the chapter owners `EqualityConstrainedProblem` and
--   `IsReducedHessianStep`, mathlib's `gradient`, and the standard gradient-matrix owner
--   `exercise127Problem.constraintGradientMatrix` viewed through `Matrix.toEuclideanLin`;
-- * primitive data vs derived API:
--   primitive/source data are the concrete objective, scalar equality constraint, denominator
--   domain, iterate recursion, and solution;
--   derived API are the concrete owner `exercise127Problem` and its single-constraint vector
--   and gradient-matrix views `exercise127Problem.constraintVector` and
--   `exercise127Problem.constraintGradientMatrix`;
-- * bridge/view layer here: the equality-constrained owner's canonical gradient matrix viewed
--   as a Euclidean linear map through `Matrix.toEuclideanLin`.

/-- The linear gap `x₂ - x₁` occurring repeatedly in the Exercise 12.7 formulas. -/
def exercise127LinearGap (x : Point) : ℝ :=
  x 1 - x 0

/-- The nonlinear gap `x₁ - x₂^2` occurring repeatedly in the Exercise 12.7 formulas. -/
def exercise127NonlinearGap (x : Point) : ℝ :=
  x 0 - (x 1) ^ (2 : ℕ)

/-- The objective function in Chapter 12 Exercise 12.7. -/
noncomputable def exercise127Objective (x : Point) : ℝ :=
  (1 / 2 : ℝ) * (x 1) ^ (2 : ℕ) - x 0 * x 1 +
    (1 / (6 * (1 - x 1) ^ (3 : ℕ))) *
      (-4 * (exercise127LinearGap x) ^ (3 : ℕ) -
        6 * (exercise127LinearGap x) ^ (2 : ℕ) * exercise127NonlinearGap x -
        12 * exercise127LinearGap x * (exercise127NonlinearGap x) ^ (2 : ℕ) -
        17 * (exercise127NonlinearGap x) ^ (3 : ℕ) +
        3 * (exercise127NonlinearGap x) ^ (4 : ℕ) / (1 - x 1))

/-- The equality constraint in Chapter 12 Exercise 12.7. -/
noncomputable def exercise127Constraint (x : Point) : ℝ :=
  x 0 +
    (1 / (1 - x 1) ^ (2 : ℕ)) *
      ((exercise127LinearGap x) ^ (2 : ℕ) +
        exercise127LinearGap x * exercise127NonlinearGap x +
        2 * (exercise127NonlinearGap x) ^ (2 : ℕ))

/-- Exercise 12.7 as the equality-constrained problem with objective `exercise127Objective`
and single equality constraint `exercise127Constraint`. -/
noncomputable def exercise127Problem : EqualityConstrainedProblem 2 1 where
  objective := exercise127Objective
  constraint := fun _ ↦ exercise127Constraint

/-- The source rational formulas of Exercise 12.7 are evaluated only on points with
`1 - x₂ ≠ 0`. -/
def exercise127DenominatorSafe (x : Point) : Prop :=
  x 1 ≠ 1

/-- A sequence in the Exercise 12.7 plane converges one-fast-one-slow to `xStar` when it
converges to `xStar` and the first-coordinate error is `O` of the square of the
second-coordinate error. -/
@[mk_iff hasOneFastOneSlowConvergenceTo_iff]
class HasOneFastOneSlowConvergenceTo (x : ℕ → Point) (xStar : Point) : Prop where
  tendsto : Tendsto x atTop (nhds xStar)
  first_isBigO_second_sq :
    (fun k ↦ |(x k - xStar) 0|) =O[atTop] fun k ↦ |(x k - xStar) 1| ^ (2 : ℕ)

/-- The unique constraint component of `exercise127Problem` is `exercise127Constraint`. -/
@[simp] theorem exercise127Problem_constraint_apply (x : Point) :
    exercise127Problem.constraint 0 x = exercise127Constraint x :=
  rfl

/-- The unique coordinate of `exercise127Problem.constraintVector x` is
`exercise127Constraint x`. -/
@[simp] theorem exercise127Problem_constraintVector_apply (x : Point) :
    exercise127Problem.constraintVector x 0 = exercise127Constraint x := by
  exact EqualityConstrainedProblem.constraintVector_apply exercise127Problem x 0

/-- The unique column of `exercise127Problem.constraintGradientMatrix x` is
`∇ exercise127Constraint x`. -/
@[simp] theorem exercise127Problem_constraintGradientMatrix_apply
    (x : Point) (row : Fin 2) :
    exercise127Problem.constraintGradientMatrix x row 0 =
      (gradient exercise127Constraint x) row := by
  exact EqualityConstrainedProblem.constraintGradientMatrix_apply
    exercise127Problem x row 0

/-- The single-column linearized constraint Jacobian `A(x)` for Exercise 12.7, viewed as a
continuous linear map `ℝ → ℝ²`. -/
noncomputable def exercise127ConstraintJacobian (x : Point) : Multiplier →L[ℝ] Point :=
  ((EuclideanSpace.proj 0 : Multiplier →L[ℝ] ℝ).smulRight
    (gradient exercise127Constraint x))

/-- For the single Exercise 12.7 equality constraint, `exercise127ConstraintJacobian x`
acts by multiplying `∇ exercise127Constraint x` with the unique multiplier coordinate. -/
@[simp] theorem exercise127ConstraintJacobian_apply
    (x : Point) (lam : Multiplier) :
    exercise127ConstraintJacobian x lam = lam 0 • gradient exercise127Constraint x :=
  rfl

/-- The Exercise 12.7 single-constraint Jacobian owner agrees with the chapter's canonical
gradient-matrix bridge for `exercise127Problem`. -/
theorem exercise127ConstraintJacobian_eq_constraintGradientMatrix (x : Point) :
    exercise127ConstraintJacobian x =
      (Matrix.toEuclideanLin
        (exercise127Problem.constraintGradientMatrix x)).toContinuousLinearMap :=
  by
    -- Compare the source-facing Jacobian owner with the canonical matrix owner coordinatewise.
    ext lam i
    fin_cases i
    · simp [exercise127ConstraintJacobian, Matrix.toEuclideanLin_apply, Matrix.mulVec, dotProduct,
        ContinuousLinearMap.smulRight_apply, mul_comm]
    · simp [exercise127ConstraintJacobian, Matrix.toEuclideanLin_apply, Matrix.mulVec, dotProduct,
        ContinuousLinearMap.smulRight_apply, mul_comm]

/-- The source initial point `(ε, ε)` for Exercise 12.7. -/
noncomputable def exercise127InitialPoint (ε : ℝ) : Point :=
  WithLp.toLp 2 ![ε, ε]

/-- The concrete iterate sequence obtained from the stage directions `d_k` by starting at
`exercise127InitialPoint ε` and updating via `x_(k+1) = x_k + d_k`. -/
noncomputable def exercise127Iterates (ε : ℝ) (d : ℕ → Point) : ℕ → Point
  | 0 => exercise127InitialPoint ε
  | k + 1 => exercise127Iterates ε d k + d k

/-- Unfolding `exercise127Iterates ε d` at stage `0` gives the source initial point `(ε, ε)`. -/
theorem exercise127Iterates_zero
    (ε : ℝ) (d : ℕ → Point) :
    exercise127Iterates ε d 0 = exercise127InitialPoint ε :=
  rfl

/-- Unfolding `exercise127Iterates ε d` at stage `k + 1` gives the update
`x_(k+1) = x_k + d_k`. -/
theorem exercise127Iterates_succ
    (ε : ℝ) (d : ℕ → Point) (k : ℕ) :
    exercise127Iterates ε d (k + 1) = exercise127Iterates ε d k + d k :=
  rfl

/-- The reported solution `(0, 0)` for Exercise 12.7. -/
noncomputable def exercise127Solution : Point :=
  WithLp.toLp 2 ![(0 : ℝ), 0]

/-- Helper for Chapter12 Exercise 12.7: the `i`-th coordinate projection on the Exercise 12.7
plane has gradient `eᵢ`. -/
theorem exercise127_hasGradientAtCoordinateProjection (i : Fin 2) (x : Point) :
    HasGradientAt (fun y : Point ↦ y i) (EuclideanSpace.single i (1 : ℝ)) x := by
  -- Reuse the standard `WithLp` coordinate-derivative API and identify the Riesz representative.
  rw [hasGradientAt_iff_hasFDerivAt]
  have hdual :
      InnerProductSpace.toDual ℝ Point (EuclideanSpace.single i (1 : ℝ)) =
        PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) i := by
    ext v
    simp [InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_single_left]
  simpa [hdual] using
    (PiLp.hasFDerivAt_apply (p := 2) (𝕜 := ℝ) (E := fun _ : Fin 2 ↦ ℝ) x i)

/-- Helper for Chapter12 Exercise 12.7: the exact `WithLp` coordinate projection is a
`fun_prop`-usable Fréchet-differentiable map with derivative the corresponding projection
functional. -/
@[fun_prop] theorem exercise127_hasFDerivAtCoordinateProjectionExact
    (i : Fin 2) (x : Point) :
    HasFDerivAt (fun y : Point ↦ y.ofLp i)
      (PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) i : Point →L[ℝ] ℝ) x := by
  -- Route correction: register the exact `WithLp.ofLp` spelling so later `fun_prop` calls can
  -- differentiate expanded Exercise 12.7 formulas without reopening the coordinate API bridge.
  simpa using (PiLp.hasFDerivAt_apply (p := 2) (𝕜 := ℝ) (E := fun _ : Fin 2 ↦ ℝ) x i)

/-- Helper for Chapter12 Exercise 12.7: the Riesz dual of the scaled basis vector `a • eᵢ`
is the scaled coordinate projection. -/
theorem exercise127_toDual_single_eq_smul_proj (i : Fin 2) (a : ℝ) :
    InnerProductSpace.toDual ℝ Point (EuclideanSpace.single i a) =
      a • PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) i := by
  -- Compare both continuous linear functionals on an arbitrary Exercise 12.7 point.
  ext v
  simp [InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_single_left]

/-- Helper for Chapter12 Exercise 12.7: expanding the constraint numerator gives a polynomial
over the single denominator `(1 - x₂)^2`. -/
theorem exercise127Constraint_eq_expanded (x : Point) :
    exercise127Constraint x =
      x 0 +
        (2 * (x 0) ^ (2 : ℕ) - 3 * x 0 * (x 1) ^ (2 : ℕ) - x 0 * x 1 +
            2 * (x 1) ^ (4 : ℕ) - (x 1) ^ (3 : ℕ) + (x 1) ^ (2 : ℕ)) /
          (1 - x 1) ^ (2 : ℕ) := by
  -- Normalize the source gaps once; the remaining numerator identity is polynomial.
  simp [exercise127Constraint, exercise127LinearGap, exercise127NonlinearGap]
  ring

/-- Helper for Chapter12 Exercise 12.7: on the safe domain `x₂ ≠ 1`, the expanded scalar
constraint formula is differentiable at `x`. -/
theorem exercise127Constraint_differentiableAt (x : Point) (hx : exercise127DenominatorSafe x) :
    DifferentiableAt ℝ exercise127Constraint x := by
  let expanded : Point → ℝ := fun y ↦
    y 0 +
      (2 * (y 0) ^ (2 : ℕ) - 3 * y 0 * (y 1) ^ (2 : ℕ) - y 0 * y 1 +
          2 * (y 1) ^ (4 : ℕ) - (y 1) ^ (3 : ℕ) + (y 1) ^ (2 : ℕ)) /
        (1 - y 1) ^ (2 : ℕ)
  have hEq : exercise127Constraint = expanded := by
    -- Switch to the expanded rational form so `fun_prop` only sees coordinate projections and
    -- scalar algebra on the safe denominator.
    funext y
    simp [expanded, exercise127Constraint_eq_expanded]
  rw [hEq]
  have hbase : 1 - x 1 ≠ 0 := sub_ne_zero.mpr hx.symm
  have hsq : (1 - x 1) ^ (2 : ℕ) ≠ 0 := pow_ne_zero 2 hbase
  -- The exact projection bridge above lets `fun_prop` differentiate the expanded formula.
  fun_prop

/-- Helper for Chapter12 Exercise 12.7: the diagonal point `(t, t)` used for the initial
reduced-Hessian step. -/
noncomputable def exercise127DiagPoint (t : ℝ) : Point :=
  WithLp.toLp 2 ![t, t]

/-- Helper for Chapter12 Exercise 12.7: the parabola point `(t², t)` used on the witness tail.
-/
noncomputable def exercise127ParabolaPoint (t : ℝ) : Point :=
  WithLp.toLp 2 ![t ^ (2 : ℕ), t]

/-- Helper for Chapter12 Exercise 12.7: the `i`-th gradient coordinate can be read from the
directional derivative along the affine basis line through `x`. -/
theorem exercise127Constraint_coordinate_eq_lineDeriv
    (x : Point) (hx : exercise127DenominatorSafe x) (i : Fin 2) :
    (gradient exercise127Constraint x) i =
      deriv
        (fun s : ℝ ↦ exercise127Constraint (x + s • EuclideanSpace.single i (1 : ℝ)))
        0 := by
  -- Route correction: instead of rebuilding the affine-line `HasDerivAt` term explicitly, move
  -- through the canonical `lineDeriv = fderiv` API at differentiable points.
  have hdiff : DifferentiableAt ℝ exercise127Constraint x :=
    exercise127Constraint_differentiableAt x hx
  -- Read the `i`-th coordinate of the gradient as the inner product with the basis vector `eᵢ`.
  calc
    (gradient exercise127Constraint x) i
        = inner ℝ (gradient exercise127Constraint x) (EuclideanSpace.single i (1 : ℝ)) := by
            simpa using
              (EuclideanSpace.inner_single_right i (1 : ℝ) (gradient exercise127Constraint x)).symm
    _ = fderiv ℝ exercise127Constraint x (EuclideanSpace.single i (1 : ℝ)) := by
          rw [inner_gradient_left]
    _ = lineDeriv ℝ exercise127Constraint x (EuclideanSpace.single i (1 : ℝ)) := by
          symm
          exact DifferentiableAt.lineDeriv_eq_fderiv (f := exercise127Constraint)
            (x := x) (v := EuclideanSpace.single i (1 : ℝ)) hdiff
    _ =
        deriv
          (fun s : ℝ ↦ exercise127Constraint (x + s • EuclideanSpace.single i (1 : ℝ)))
          0 := rfl

/-- Helper for Chapter12 Exercise 12.7: the scalar tail update
`t ↦ t / (1 + √(2 - 2 t))`. -/
noncomputable def exercise127SlowStep (t : ℝ) : ℝ :=
  t / (1 + Real.sqrt (2 - 2 * t))

/-- Helper for Chapter12 Exercise 12.7: the scalar tail sequence that drives the witness path.
-/
noncomputable def exercise127TailSeq (ε : ℝ) : ℕ → ℝ
  | 0 => ε
  | k + 1 => exercise127SlowStep (exercise127TailSeq ε k)

/-- Helper for Chapter12 Exercise 12.7: the explicit witness path starts with the diagonal point
and then follows the parabola tail. -/
noncomputable def exercise127WitnessPath (ε : ℝ) : ℕ → Point
  | 0 => exercise127DiagPoint ε
  | k + 1 => exercise127ParabolaPoint (exercise127TailSeq ε k)

/-- Helper for Chapter12 Exercise 12.7: the stage direction is the difference between two
consecutive witness-path points. -/
noncomputable def exercise127WitnessDirection (ε : ℝ) (k : ℕ) : Point :=
  exercise127WitnessPath ε (k + 1) - exercise127WitnessPath ε k

/-- Helper for Chapter12 Exercise 12.7: the slow scalar update is positive on positive inputs
below the safe threshold `1`. -/
theorem exercise127SlowStep_pos {t : ℝ} (ht : 0 < t) (ht1 : t < 1) :
    0 < exercise127SlowStep t := by
  -- The source denominator `1 + √(2 - 2 t)` stays positive on `0 < t < 1`.
  unfold exercise127SlowStep
  have hsqrt : 0 ≤ Real.sqrt (2 - 2 * t) := Real.sqrt_nonneg (2 - 2 * t)
  positivity

/-- Helper for Chapter12 Exercise 12.7: the slow scalar update is strictly smaller than the
current tail parameter on `0 < t < 1`. -/
theorem exercise127SlowStep_lt_self {t : ℝ} (ht : 0 < t) (ht1 : t < 1) :
    exercise127SlowStep t < t := by
  -- The denominator is strictly larger than `1`, so dividing `t` by it shrinks `t`.
  unfold exercise127SlowStep
  have hsqrt_pos : 0 < Real.sqrt (2 - 2 * t) := by
    apply Real.sqrt_pos.2
    nlinarith
  have hden : 0 < 1 + Real.sqrt (2 - 2 * t) := by positivity
  refine (div_lt_iff₀ hden).2 ?_
  nlinarith

/-- Helper for Chapter12 Exercise 12.7: once `t ≤ 1 / 2`, the slow update contracts by at
least the factor `1 / 2`. -/
theorem exercise127SlowStep_le_half {t : ℝ} (ht : 0 ≤ t) (htHalf : t ≤ 1 / 2) :
    exercise127SlowStep t ≤ t / 2 := by
  -- The source denominator satisfies `1 + √(2 - 2 t) ≥ 2` on `t ≤ 1 / 2`.
  unfold exercise127SlowStep
  have hsqrt : 1 ≤ Real.sqrt (2 - 2 * t) := by
    rw [Real.one_le_sqrt]
    nlinarith
  have hden : 0 < 1 + Real.sqrt (2 - 2 * t) := by positivity
  refine (div_le_iff₀ hden).2 ?_
  nlinarith

/-- Helper for Chapter12 Exercise 12.7: every tail parameter remains positive and below
`1 / 8` once `0 < ε < 1 / 8`. -/
theorem exercise127TailSeq_pos_lt_eighth {ε : ℝ} (hε : 0 < ε) (hεSmall : ε < 1 / 8) :
    ∀ k : ℕ, 0 < exercise127TailSeq ε k ∧ exercise127TailSeq ε k < 1 / 8
  | 0 => by simpa [exercise127TailSeq] using And.intro hε hεSmall
  | k + 1 => by
      rcases exercise127TailSeq_pos_lt_eighth hε hεSmall k with ⟨hkPos, hkSmall⟩
      have hkOne : exercise127TailSeq ε k < 1 := by nlinarith
      constructor
      · -- The tail update keeps the scalar strictly positive.
        exact exercise127SlowStep_pos hkPos hkOne
      · -- The tail update is strictly smaller than the previous term, hence still below `1 / 8`.
        exact (exercise127SlowStep_lt_self hkPos hkOne).trans hkSmall

/-- Helper for Chapter12 Exercise 12.7: the tail sequence is dominated by the geometric
majorant `ε * (1 / 2)^k`. -/
theorem exercise127TailSeq_le_geom {ε : ℝ} (hε : 0 < ε) (hεSmall : ε < 1 / 8) :
    ∀ k : ℕ, exercise127TailSeq ε k ≤ ε * (1 / 2 : ℝ) ^ k
  | 0 => by simp [exercise127TailSeq]
  | k + 1 => by
      rcases exercise127TailSeq_pos_lt_eighth hε hεSmall k with ⟨hkPos, hkSmall⟩
      calc
        exercise127TailSeq ε (k + 1)
            = exercise127SlowStep (exercise127TailSeq ε k) := rfl
        _ ≤ exercise127TailSeq ε k / 2 := by
              apply exercise127SlowStep_le_half
              · linarith
              · nlinarith
        _ ≤ (ε * (1 / 2 : ℝ) ^ k) / 2 := by
              gcongr
              exact exercise127TailSeq_le_geom hε hεSmall k
        _ = ε * (1 / 2 : ℝ) ^ (k + 1) := by
              ring

/-- Helper for Chapter12 Exercise 12.7: the tail sequence tends to `0` because it is squeezed
by the geometric sequence `ε * (1 / 2)^k`. -/
theorem exercise127TailSeq_tendsto_zero {ε : ℝ} (hε : 0 < ε) (hεSmall : ε < 1 / 8) :
    Tendsto (exercise127TailSeq ε) atTop (nhds 0) := by
  -- Compare the tail sequence with the convergent geometric majorant.
  have hGeom :
      Tendsto (fun k : ℕ ↦ ε * (1 / 2 : ℝ) ^ k) atTop (nhds 0) := by
    have hpow :
        Tendsto (fun k : ℕ ↦ (1 / 2 : ℝ) ^ k) atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)
    simpa [mul_comm] using hpow.const_mul ε
  refine squeeze_zero
    (fun k ↦ ?_)
    (fun k ↦ ?_)
    hGeom
  · linarith [(exercise127TailSeq_pos_lt_eighth hε hεSmall k).1]
  · exact exercise127TailSeq_le_geom hε hεSmall k

/-- Helper for Chapter12 Exercise 12.7: using the witness directions recovers the witness path
as the concrete iterate sequence. -/
theorem exercise127Iterates_witnessDirection_eq (ε : ℝ) :
    exercise127Iterates ε (exercise127WitnessDirection ε) = exercise127WitnessPath ε := by
  -- The witness direction is defined as the stagewise path difference, so the iterate recursion
  -- telescopes back to the witness path.
  funext k
  induction k with
  | zero =>
      rfl
  | succ k hk =>
      rw [exercise127Iterates_succ, hk]
      simp [exercise127WitnessDirection, sub_eq_add_neg, add_assoc, add_left_comm, add_comm]

/-- Helper for Chapter12 Exercise 12.7: on the diagonal point `(t, t)`, the source constraint
reduces to the scalar polynomial `t (2 t + 1)`. -/
theorem exercise127Constraint_diagPoint (t : ℝ) (ht : t ≠ 1) :
    exercise127Constraint (exercise127DiagPoint t) = t * (2 * t + 1) := by
  -- Substitute the diagonal data into the expanded constraint formula and simplify.
  rw [exercise127Constraint_eq_expanded]
  simp [exercise127DiagPoint, pow_two]
  have hden : 1 - t ≠ 0 := sub_ne_zero.mpr ht.symm
  field_simp [hden]
  ring_nf

/-- Helper for Chapter12 Exercise 12.7: on the parabola point `(t², t)`, the source constraint
reduces to `2 t²`. -/
theorem exercise127Constraint_parabolaPoint (t : ℝ) (ht : t ≠ 1) :
    exercise127Constraint (exercise127ParabolaPoint t) = 2 * t ^ (2 : ℕ) := by
  -- Substitute the parabola data into the expanded constraint formula and cancel the denominator.
  rw [exercise127Constraint_eq_expanded]
  simp [exercise127ParabolaPoint, pow_two]
  have hden : 1 - t ≠ 0 := sub_ne_zero.mpr ht.symm
  field_simp [hden]
  ring_nf

/-- Helper for Chapter12 Exercise 12.7: the adjoint of the single-constraint Jacobian is the
single-coordinate inner-product functional `p ↦ ⟪p, ∇c(x)⟫`. -/
theorem exercise127ConstraintJacobian_adjoint_apply (x p : Point) :
    (exercise127ConstraintJacobian x).adjoint p =
      EuclideanSpace.single 0 (inner ℝ p (gradient exercise127Constraint x)) := by
  -- Evaluate the unique multiplier coordinate by the adjoint defining identity.
  ext i
  fin_cases i
  simpa [exercise127ConstraintJacobian_apply, EuclideanSpace.inner_single_right, one_smul] using
    (exercise127ConstraintJacobian x).adjoint_inner_left
      (EuclideanSpace.single 0 (1 : ℝ)) p

/-- Helper for Chapter12 Exercise 12.7: the adjoint of the reduced-space generator
`u ↦ u₀ • v` is the unique reduced coordinate `⟪p, v⟫`. -/
theorem exercise127ReducedGenerator_adjoint_apply (v p : Point) :
    ((((EuclideanSpace.proj 0 : Reduced →L[ℝ] ℝ).smulRight v : Reduced →L[ℝ] Point)).adjoint p) =
      EuclideanSpace.single 0 (inner ℝ p v) := by
  -- Evaluate the unique reduced coordinate by the adjoint identity against the basis vector.
  ext i
  fin_cases i
  simpa [ContinuousLinearMap.smulRight_apply, EuclideanSpace.inner_single_right, one_smul] using
    ((((EuclideanSpace.proj 0 : Reduced →L[ℝ] ℝ).smulRight v : Reduced →L[ℝ] Point)).adjoint_inner_left
      (EuclideanSpace.single 0 (1 : ℝ)) p)

/-- Helper for Chapter12 Exercise 12.7: the shared moving denominator
`s ↦ ((1 - (a + s))^2)⁻¹` has derivative `2 / (1 - a)^3` at `s = 0`. -/
theorem shiftedReciprocalSquare_hasDerivAt
    {a : ℝ} (ha : a ≠ 1) :
    HasDerivAt
      (fun s : ℝ ↦ ((1 - (a + s)) ^ (2 : ℕ))⁻¹)
      (2 / (1 - a) ^ (3 : ℕ)) 0 := by
  -- Differentiate the shared reciprocal once, then square that reciprocal in the stable
  -- multiplicative normal form used by the branch proofs.
  have hshift : HasDerivAt (fun s : ℝ ↦ 1 - (a + s)) (-1) 0 := by
    simpa [sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using
      ((hasDerivAt_id' 0).const_add a).neg.const_add 1
  have hbase : 1 - a ≠ 0 := sub_ne_zero.mpr ha.symm
  have hrecip :
      HasDerivAt (((fun s : ℝ ↦ 1 - (a + s)))⁻¹) ((1 - a)⁻¹ ^ (2 : ℕ)) 0 := by
    simpa [pow_two, div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using
      hshift.inv (by simpa using hbase)
  have hmul :
      HasDerivAt
        ((((fun s : ℝ ↦ 1 - (a + s)))⁻¹) * (((fun s : ℝ ↦ 1 - (a + s)))⁻¹))
        (2 / (1 - a) ^ (3 : ℕ)) 0 := by
    have hraw := hrecip.mul hrecip
    have hder :
        ((1 - a)⁻¹ ^ (2 : ℕ)) * ((((fun s : ℝ ↦ 1 - (a + s)))⁻¹) 0) +
            ((((fun s : ℝ ↦ 1 - (a + s)))⁻¹) 0) * ((1 - a)⁻¹ ^ (2 : ℕ)) =
          2 / (1 - a) ^ (3 : ℕ) := by
      simp
      field_simp [sub_ne_zero.mpr ha.symm]
      ring
    rw [hder] at hraw
    exact hraw
  have hprod :
      HasDerivAt (fun s : ℝ ↦ (1 - (a + s))⁻¹ * (1 - (a + s))⁻¹)
        (2 / (1 - a) ^ (3 : ℕ)) 0 := by
    change HasDerivAt
      ((((fun s : ℝ ↦ 1 - (a + s)))⁻¹) * (((fun s : ℝ ↦ 1 - (a + s)))⁻¹))
      (2 / (1 - a) ^ (3 : ℕ)) 0
    exact hmul
  simpa [pow_two] using hprod

/-- Helper for Chapter12 Exercise 12.7: in the one-dimensional reduced space, the scalar
operator `(-a / b) • id` sends the generator coordinate `single 0 b` to `- single 0 a`
whenever `b ≠ 0`. -/
theorem exercise127ReducedIdentity_smul_single
    {a b : ℝ} (hb : b ≠ 0) :
    ((((-a / b) • ContinuousLinearMap.id ℝ Reduced) (EuclideanSpace.single 0 b)) : Reduced) =
      -EuclideanSpace.single 0 a := by
  -- The reduced equation is one-dimensional, so it is exactly the scalar identity
  -- `(-a / b) * b = -a`.
  ext i
  fin_cases i
  change (-a / b) * b = -a
  field_simp [hb]

/-- Helper for Chapter12 Exercise 12.7: the two coordinate lines through the diagonal witness
point carry the source one-variable derivatives needed for the gradient formula. -/
theorem exercise127Constraint_diagCoordinateLineHasDerivAt
    {t : ℝ} (ht : t ≠ 1) :
    HasDerivAt
        (fun s : ℝ ↦
          exercise127Constraint
            (exercise127DiagPoint t + s • EuclideanSpace.single 0 (1 : ℝ)))
        ((2 * t + 1) / (1 - t)) 0 ∧
      HasDerivAt
        (fun s : ℝ ↦
          exercise127Constraint
            (exercise127DiagPoint t + s • EuclideanSpace.single 1 (1 : ℝ)))
        (t * (1 - 4 * t) / (1 - t)) 0 := by
  have hden : 1 - t ≠ 0 := sub_ne_zero.mpr ht.symm
  constructor
  · -- Rewrite the diagonal `e₀` line to a scalar rational function and differentiate it by
    -- the standard one-variable calculus rules.
    have hEq :
        (fun s : ℝ ↦
          exercise127Constraint
            (exercise127DiagPoint t + s • EuclideanSpace.single 0 (1 : ℝ))) =
          fun s : ℝ ↦
            t + s +
              (2 * (t + s) ^ (2 : ℕ) - 3 * (t + s) * t ^ (2 : ℕ) - (t + s) * t +
                  2 * t ^ (4 : ℕ) - t ^ (3 : ℕ) + t ^ (2 : ℕ)) /
                (1 - t) ^ (2 : ℕ) := by
      funext s
      rw [exercise127Constraint_eq_expanded]
      simp [exercise127DiagPoint, pow_two]
    rw [hEq]
    have hshift : HasDerivAt (fun s : ℝ ↦ t + s) 1 0 := by
      simpa [add_comm, add_left_comm, add_assoc] using (hasDerivAt_id' 0).const_add t
    have hshiftSq : HasDerivAt (fun s : ℝ ↦ (t + s) ^ (2 : ℕ)) (2 * t) 0 := by
      have hf : HasDerivAt (fun x : ℝ ↦ x ^ (2 : ℕ)) (2 * t) (t + 0) := by
        simpa using (hasDerivAt_pow 2 t)
      simpa using hf.comp_const_add t 0
    have hconst :
        HasDerivAt (fun _ : ℝ ↦ 2 * t ^ (4 : ℕ) - t ^ (3 : ℕ) + t ^ (2 : ℕ)) 0 0 := by
      simpa using
        (hasDerivAt_const (x := (0 : ℝ)) (2 * t ^ (4 : ℕ) - t ^ (3 : ℕ) + t ^ (2 : ℕ)))
    have hnumRaw :
        HasDerivAt
          (fun s : ℝ ↦
            ((t + s) ^ (2 : ℕ) * 2 - (t + s) * (3 * t ^ (2 : ℕ))) - (t + s) * t +
              (2 * t ^ (4 : ℕ) - t ^ (3 : ℕ) + t ^ (2 : ℕ)))
          (((2 * t) * 2 - 1 * (3 * t ^ (2 : ℕ))) - 1 * t + 0) 0 := by
      exact (((hshiftSq.mul_const 2).sub (hshift.mul_const (3 * t ^ (2 : ℕ)))).sub
        (hshift.mul_const t)).add hconst
    have hfracRaw :
        HasDerivAt
          (fun s : ℝ ↦
            (((t + s) ^ (2 : ℕ) * 2 - (t + s) * (3 * t ^ (2 : ℕ))) - (t + s) * t +
                (2 * t ^ (4 : ℕ) - t ^ (3 : ℕ) + t ^ (2 : ℕ))) /
              (1 - t) ^ (2 : ℕ))
          ((((2 * t) * 2 - 1 * (3 * t ^ (2 : ℕ))) - 1 * t + 0) / (1 - t) ^ (2 : ℕ)) 0 := by
      simpa using hnumRaw.div_const ((1 - t) ^ (2 : ℕ))
    have hraw :
        HasDerivAt
          (fun s : ℝ ↦
            (t + s) +
              ((((t + s) ^ (2 : ℕ) * 2 - (t + s) * (3 * t ^ (2 : ℕ))) - (t + s) * t +
                  (2 * t ^ (4 : ℕ) - t ^ (3 : ℕ) + t ^ (2 : ℕ))) /
                (1 - t) ^ (2 : ℕ)))
          (1 + ((((2 * t) * 2 - 1 * (3 * t ^ (2 : ℕ))) - 1 * t + 0) / (1 - t) ^ (2 : ℕ))) 0 := by
      exact hshift.add hfracRaw
    have hfun :
        (fun s : ℝ ↦
          (t + s) +
            ((((t + s) ^ (2 : ℕ) * 2 - (t + s) * (3 * t ^ (2 : ℕ))) - (t + s) * t +
                (2 * t ^ (4 : ℕ) - t ^ (3 : ℕ) + t ^ (2 : ℕ))) /
              (1 - t) ^ (2 : ℕ))) =
          (fun s : ℝ ↦
            t + s +
              (2 * (t + s) ^ (2 : ℕ) - 3 * (t + s) * t ^ (2 : ℕ) - (t + s) * t +
                  (2 * t ^ (4 : ℕ) - t ^ (3 : ℕ) + t ^ (2 : ℕ))) /
                (1 - t) ^ (2 : ℕ)) := by
      funext s
      ring
    have hder :
        1 + ((((2 * t) * 2 - 1 * (3 * t ^ (2 : ℕ))) - 1 * t + 0) / (1 - t) ^ (2 : ℕ)) =
          (2 * t + 1) / (1 - t) := by
      field_simp [hden]
      ring
    have hparen :
        (fun x : ℝ ↦
          t + x +
            (2 * (t + x) ^ (2 : ℕ) - 3 * (t + x) * t ^ (2 : ℕ) - (t + x) * t +
                (2 * t ^ (4 : ℕ) - t ^ (3 : ℕ) + t ^ (2 : ℕ))) / (1 - t) ^ (2 : ℕ)) =
          (fun x : ℝ ↦
            t + x +
              (2 * (t + x) ^ (2 : ℕ) - 3 * (t + x) * t ^ (2 : ℕ) - (t + x) * t +
                  2 * t ^ (4 : ℕ) - t ^ (3 : ℕ) + t ^ (2 : ℕ)) / (1 - t) ^ (2 : ℕ)) := by
      funext x
      ring
    rw [hfun, hder] at hraw
    rw [hparen] at hraw
    exact hraw
  · -- Rewrite the diagonal `e₁` line to a scalar rational function and differentiate it by
    -- a product rule against the shared reciprocal-square denominator.
    have hEq :
        (fun s : ℝ ↦
          exercise127Constraint
            (exercise127DiagPoint t + s • EuclideanSpace.single 1 (1 : ℝ))) =
          fun s : ℝ ↦
            t +
              (2 * t ^ (2 : ℕ) - 3 * t * (t + s) ^ (2 : ℕ) - t * (t + s) +
                  2 * (t + s) ^ (4 : ℕ) - (t + s) ^ (3 : ℕ) + (t + s) ^ (2 : ℕ)) /
                (1 - (t + s)) ^ (2 : ℕ) := by
      funext s
      rw [exercise127Constraint_eq_expanded]
      simp [exercise127DiagPoint, pow_two]
    rw [hEq]
    let numerator : ℝ → ℝ := fun s : ℝ ↦
      2 * t ^ (2 : ℕ) - 3 * t * (t + s) ^ (2 : ℕ) - t * (t + s) +
        2 * (t + s) ^ (4 : ℕ) - (t + s) ^ (3 : ℕ) + (t + s) ^ (2 : ℕ)
    have hsplit :
        (fun s : ℝ ↦
          t +
            (2 * t ^ (2 : ℕ) - 3 * t * (t + s) ^ (2 : ℕ) - t * (t + s) +
                2 * (t + s) ^ (4 : ℕ) - (t + s) ^ (3 : ℕ) + (t + s) ^ (2 : ℕ)) /
              (1 - (t + s)) ^ (2 : ℕ)) =
          (fun s : ℝ ↦ t + numerator s * (((1 - (t + s)) ^ (2 : ℕ))⁻¹)) := by
      funext s
      simp [numerator, div_eq_mul_inv]
    rw [hsplit]
    have hnum :
        HasDerivAt numerator (t * (1 - t) * (1 - 8 * t)) 0 := by
      -- Differentiate the moving numerator term-by-term using the shifted powers of `t + s`.
      have hshift : HasDerivAt (fun s : ℝ ↦ t + s) 1 0 := by
        simpa [add_comm, add_left_comm, add_assoc] using (hasDerivAt_id' 0).const_add t
      have hshiftSq : HasDerivAt (fun s : ℝ ↦ (t + s) ^ (2 : ℕ)) (2 * t) 0 := by
        have hf : HasDerivAt (fun x : ℝ ↦ x ^ (2 : ℕ)) (2 * t) (t + 0) := by
          simpa using (hasDerivAt_pow 2 t)
        simpa using hf.comp_const_add t 0
      have hshiftCube : HasDerivAt (fun s : ℝ ↦ (t + s) ^ (3 : ℕ)) (3 * t ^ (2 : ℕ)) 0 := by
        have hf : HasDerivAt (fun x : ℝ ↦ x ^ (3 : ℕ)) (3 * t ^ (2 : ℕ)) (t + 0) := by
          simpa using (hasDerivAt_pow 3 t)
        simpa using hf.comp_const_add t 0
      have hshiftQuart : HasDerivAt (fun s : ℝ ↦ (t + s) ^ (4 : ℕ)) (4 * t ^ (3 : ℕ)) 0 := by
        have hf : HasDerivAt (fun x : ℝ ↦ x ^ (4 : ℕ)) (4 * t ^ (3 : ℕ)) (t + 0) := by
          simpa using (hasDerivAt_pow 4 t)
        simpa using hf.comp_const_add t 0
      have hconst : HasDerivAt (fun _ : ℝ ↦ 2 * t ^ (2 : ℕ)) 0 0 := by
        simpa using (hasDerivAt_const (x := (0 : ℝ)) (2 * t ^ (2 : ℕ)))
      have hnumRaw :
          HasDerivAt
            (fun s : ℝ ↦
              (((((2 * t ^ (2 : ℕ) + (-3 * t * (t + s) ^ (2 : ℕ))) + (-t * (t + s))) +
                    2 * (t + s) ^ (4 : ℕ)) +
                  (-1) * (t + s) ^ (3 : ℕ)) +
                (t + s) ^ (2 : ℕ)))
            (0 + (-3 * t) * (2 * t) + (-t) * 1 + 2 * (4 * t ^ (3 : ℕ)) +
              (-1) * (3 * t ^ (2 : ℕ)) + 2 * t) 0 := by
        exact ((((hconst.add (hshiftSq.const_mul (-3 * t))).add (hshift.const_mul (-t))).add
          (hshiftQuart.const_mul 2)).add (hshiftCube.const_mul (-1))).add hshiftSq
      have hnumEq :
          numerator =
            (fun s : ℝ ↦
              (((((2 * t ^ (2 : ℕ) + (-3 * t * (t + s) ^ (2 : ℕ))) + (-t * (t + s))) +
                    2 * (t + s) ^ (4 : ℕ)) +
                  (-1) * (t + s) ^ (3 : ℕ)) +
                (t + s) ^ (2 : ℕ))) := by
        funext s
        ring
      have hnumDer :
          0 + (-3 * t) * (2 * t) + (-t) * 1 + 2 * (4 * t ^ (3 : ℕ)) +
              (-1) * (3 * t ^ (2 : ℕ)) + 2 * t =
            t * (1 - t) * (1 - 8 * t) := by
        ring
      have hnum : HasDerivAt numerator
          (0 + (-3 * t) * (2 * t) + (-t) * 1 + 2 * (4 * t ^ (3 : ℕ)) +
            (-1) * (3 * t ^ (2 : ℕ)) + 2 * t) 0 := by
        simpa [hnumEq] using hnumRaw
      rw [hnumDer] at hnum
      exact hnum
    have hnumZero :
        numerator 0 = 2 * t ^ (2 : ℕ) * (1 - t) ^ (2 : ℕ) := by
      -- Evaluating the numerator at `s = 0` leaves the expected squared denominator factor.
      unfold numerator
      ring
    have hrecip :
        HasDerivAt (fun s : ℝ ↦ ((1 - (t + s)) ^ (2 : ℕ))⁻¹)
          (2 / (1 - t) ^ (3 : ℕ)) 0 :=
      shiftedReciprocalSquare_hasDerivAt ht
    have hprod :
        HasDerivAt
          (fun s : ℝ ↦ numerator s * (((1 - (t + s)) ^ (2 : ℕ))⁻¹))
          (t * (1 - 4 * t) / (1 - t)) 0 := by
      -- Combine the numerator and denominator derivatives, then clear the final scalar fraction.
      have hraw := hnum.mul hrecip
      rw [hnumZero] at hraw
      have hder :
          t * (1 - t) * (1 - 8 * t) * (((1 - (t + 0)) ^ (2 : ℕ))⁻¹) +
              2 * t ^ (2 : ℕ) * (1 - t) ^ (2 : ℕ) * (2 / (1 - t) ^ (3 : ℕ)) =
            t * (1 - 4 * t) / (1 - t) := by
        simp
        field_simp [hden]
        ring
      rw [hder] at hraw
      exact hraw
    -- The leading `t` term is constant, so the derivative is exactly the product derivative.
    change HasDerivAt ((fun _ : ℝ ↦ t) + fun s : ℝ ↦ numerator s * (((1 - (t + s)) ^ (2 : ℕ))⁻¹))
      (t * (1 - 4 * t) / (1 - t)) 0
    simpa using (hasDerivAt_const (x := (0 : ℝ)) t).add hprod

/-- Helper for Chapter12 Exercise 12.7: the two coordinate lines through the parabola witness
point carry the source one-variable derivatives needed for the gradient formula. -/
theorem exercise127Constraint_parabolaCoordinateLineHasDerivAt
    {t : ℝ} (ht : t ≠ 1) :
    HasDerivAt
        (fun s : ℝ ↦
          exercise127Constraint
            (exercise127ParabolaPoint t + s • EuclideanSpace.single 0 (1 : ℝ)))
        ((1 - 2 * t) / (1 - t)) 0 ∧
      HasDerivAt
        (fun s : ℝ ↦
          exercise127Constraint
            (exercise127ParabolaPoint t + s • EuclideanSpace.single 1 (1 : ℝ)))
        (2 * t / (1 - t)) 0 := by
  have hden : 1 - t ≠ 0 := sub_ne_zero.mpr ht.symm
  constructor
  · -- Rewrite the parabola `e₀` line to a scalar rational function and differentiate it by
    -- the standard one-variable calculus rules.
    have hEq :
        (fun s : ℝ ↦
          exercise127Constraint
            (exercise127ParabolaPoint t + s • EuclideanSpace.single 0 (1 : ℝ))) =
          fun s : ℝ ↦
            t ^ (2 : ℕ) + s +
              (2 * (t ^ (2 : ℕ) + s) ^ (2 : ℕ) -
                  3 * (t ^ (2 : ℕ) + s) * t ^ (2 : ℕ) -
                  (t ^ (2 : ℕ) + s) * t + 2 * (t ^ (2 : ℕ)) ^ (2 : ℕ) - t ^ (3 : ℕ) +
                  t ^ (2 : ℕ)) /
                (1 - t) ^ (2 : ℕ) := by
      funext s
      rw [exercise127Constraint_eq_expanded]
      simp [exercise127ParabolaPoint, pow_two]
      ring_nf
    rw [hEq]
    have hshift : HasDerivAt (fun s : ℝ ↦ t ^ (2 : ℕ) + s) 1 0 := by
      simpa [add_comm, add_left_comm, add_assoc] using
        (hasDerivAt_id' 0).const_add (t ^ (2 : ℕ))
    have hshiftSq :
        HasDerivAt (fun s : ℝ ↦ (t ^ (2 : ℕ) + s) ^ (2 : ℕ)) (2 * t ^ (2 : ℕ)) 0 := by
      have hf : HasDerivAt (fun x : ℝ ↦ x ^ (2 : ℕ)) (2 * t ^ (2 : ℕ)) (t ^ (2 : ℕ) + 0) := by
        simpa using (hasDerivAt_pow 2 (t ^ (2 : ℕ)))
      simpa using hf.comp_const_add (t ^ (2 : ℕ)) 0
    have hconst :
        HasDerivAt
          (fun _ : ℝ ↦ 2 * (t ^ (2 : ℕ)) ^ (2 : ℕ) - t ^ (3 : ℕ) + t ^ (2 : ℕ))
          0 0 := by
      simpa using
        (hasDerivAt_const (x := (0 : ℝ))
          (2 * (t ^ (2 : ℕ)) ^ (2 : ℕ) - t ^ (3 : ℕ) + t ^ (2 : ℕ)))
    have hnumRaw :
        HasDerivAt
          (fun s : ℝ ↦
            ((t ^ (2 : ℕ) + s) ^ (2 : ℕ) * 2 - (t ^ (2 : ℕ) + s) * (3 * t ^ (2 : ℕ))) -
                (t ^ (2 : ℕ) + s) * t +
              (2 * (t ^ (2 : ℕ)) ^ (2 : ℕ) - t ^ (3 : ℕ) + t ^ (2 : ℕ)))
          (((2 * t ^ (2 : ℕ)) * 2 - 1 * (3 * t ^ (2 : ℕ))) - 1 * t + 0) 0 := by
      exact (((hshiftSq.mul_const 2).sub (hshift.mul_const (3 * t ^ (2 : ℕ)))).sub
        (hshift.mul_const t)).add hconst
    have hfracRaw :
        HasDerivAt
          (fun s : ℝ ↦
            (((t ^ (2 : ℕ) + s) ^ (2 : ℕ) * 2 - (t ^ (2 : ℕ) + s) * (3 * t ^ (2 : ℕ))) -
                  (t ^ (2 : ℕ) + s) * t +
                (2 * (t ^ (2 : ℕ)) ^ (2 : ℕ) - t ^ (3 : ℕ) + t ^ (2 : ℕ))) /
              (1 - t) ^ (2 : ℕ))
          ((((2 * t ^ (2 : ℕ)) * 2 - 1 * (3 * t ^ (2 : ℕ))) - 1 * t + 0) / (1 - t) ^ (2 : ℕ))
          0 := by
      simpa using hnumRaw.div_const ((1 - t) ^ (2 : ℕ))
    have hraw :
        HasDerivAt
          (fun s : ℝ ↦
            (t ^ (2 : ℕ) + s) +
              ((((t ^ (2 : ℕ) + s) ^ (2 : ℕ) * 2 - (t ^ (2 : ℕ) + s) * (3 * t ^ (2 : ℕ))) -
                    (t ^ (2 : ℕ) + s) * t +
                  (2 * (t ^ (2 : ℕ)) ^ (2 : ℕ) - t ^ (3 : ℕ) + t ^ (2 : ℕ))) /
                (1 - t) ^ (2 : ℕ)))
          (1 + ((((2 * t ^ (2 : ℕ)) * 2 - 1 * (3 * t ^ (2 : ℕ))) - 1 * t + 0) /
              (1 - t) ^ (2 : ℕ))) 0 := by
      exact hshift.add hfracRaw
    have hfun :
        (fun s : ℝ ↦
          (t ^ (2 : ℕ) + s) +
            ((((t ^ (2 : ℕ) + s) ^ (2 : ℕ) * 2 - (t ^ (2 : ℕ) + s) * (3 * t ^ (2 : ℕ))) -
                  (t ^ (2 : ℕ) + s) * t +
                (2 * (t ^ (2 : ℕ)) ^ (2 : ℕ) - t ^ (3 : ℕ) + t ^ (2 : ℕ))) /
              (1 - t) ^ (2 : ℕ))) =
          (fun s : ℝ ↦
            t ^ (2 : ℕ) + s +
              (2 * (t ^ (2 : ℕ) + s) ^ (2 : ℕ) - 3 * (t ^ (2 : ℕ) + s) * t ^ (2 : ℕ) -
                  (t ^ (2 : ℕ) + s) * t +
                (2 * (t ^ (2 : ℕ)) ^ (2 : ℕ) - t ^ (3 : ℕ) + t ^ (2 : ℕ))) /
                (1 - t) ^ (2 : ℕ)) := by
      funext s
      ring
    have hder :
        1 + ((((2 * t ^ (2 : ℕ)) * 2 - 1 * (3 * t ^ (2 : ℕ))) - 1 * t + 0) / (1 - t) ^ (2 : ℕ))
          = (1 - 2 * t) / (1 - t) := by
      field_simp [hden]
      ring
    have hparen :
        (fun x : ℝ ↦
          t ^ (2 : ℕ) + x +
            (2 * (t ^ (2 : ℕ) + x) ^ (2 : ℕ) - 3 * (t ^ (2 : ℕ) + x) * t ^ (2 : ℕ) -
                (t ^ (2 : ℕ) + x) * t + (2 * (t ^ (2 : ℕ)) ^ (2 : ℕ) - t ^ (3 : ℕ) + t ^ (2 : ℕ))) /
              (1 - t) ^ (2 : ℕ)) =
          (fun x : ℝ ↦
            t ^ (2 : ℕ) + x +
              (2 * (t ^ (2 : ℕ) + x) ^ (2 : ℕ) - 3 * (t ^ (2 : ℕ) + x) * t ^ (2 : ℕ) -
                  (t ^ (2 : ℕ) + x) * t + 2 * (t ^ (2 : ℕ)) ^ (2 : ℕ) - t ^ (3 : ℕ) +
                  t ^ (2 : ℕ)) / (1 - t) ^ (2 : ℕ)) := by
      funext x
      ring
    rw [hfun, hder] at hraw
    rw [hparen] at hraw
    exact hraw
  · -- Rewrite the parabola `e₁` line to a scalar rational function and differentiate it by
    -- a product rule against the shared reciprocal-square denominator.
    have hEq :
        (fun s : ℝ ↦
          exercise127Constraint
            (exercise127ParabolaPoint t + s • EuclideanSpace.single 1 (1 : ℝ))) =
          fun s : ℝ ↦
            t ^ (2 : ℕ) +
              (2 * (t ^ (2 : ℕ)) ^ (2 : ℕ) - 3 * t ^ (2 : ℕ) * (t + s) ^ (2 : ℕ) -
                  t ^ (2 : ℕ) * (t + s) + 2 * (t + s) ^ (4 : ℕ) - (t + s) ^ (3 : ℕ) +
                  (t + s) ^ (2 : ℕ)) /
                (1 - (t + s)) ^ (2 : ℕ) := by
      funext s
      rw [exercise127Constraint_eq_expanded]
      simp [exercise127ParabolaPoint, pow_two]
    rw [hEq]
    let numerator : ℝ → ℝ := fun s : ℝ ↦
      2 * (t ^ (2 : ℕ)) ^ (2 : ℕ) - 3 * t ^ (2 : ℕ) * (t + s) ^ (2 : ℕ) -
        t ^ (2 : ℕ) * (t + s) + 2 * (t + s) ^ (4 : ℕ) - (t + s) ^ (3 : ℕ) +
        (t + s) ^ (2 : ℕ)
    have hsplit :
        (fun s : ℝ ↦
          t ^ (2 : ℕ) +
            (2 * (t ^ (2 : ℕ)) ^ (2 : ℕ) - 3 * t ^ (2 : ℕ) * (t + s) ^ (2 : ℕ) -
                t ^ (2 : ℕ) * (t + s) + 2 * (t + s) ^ (4 : ℕ) - (t + s) ^ (3 : ℕ) +
                (t + s) ^ (2 : ℕ)) /
              (1 - (t + s)) ^ (2 : ℕ)) =
          (fun s : ℝ ↦ t ^ (2 : ℕ) + numerator s * (((1 - (t + s)) ^ (2 : ℕ))⁻¹)) := by
      funext s
      simp [numerator, div_eq_mul_inv]
    rw [hsplit]
    have hnum :
        HasDerivAt numerator (2 * t * (1 - t) ^ (2 : ℕ)) 0 := by
      -- Differentiate the moving numerator term-by-term using the shifted powers of `t + s`.
      have hshift : HasDerivAt (fun s : ℝ ↦ t + s) 1 0 := by
        simpa [add_comm, add_left_comm, add_assoc] using (hasDerivAt_id' 0).const_add t
      have hshiftSq : HasDerivAt (fun s : ℝ ↦ (t + s) ^ (2 : ℕ)) (2 * t) 0 := by
        have hf : HasDerivAt (fun x : ℝ ↦ x ^ (2 : ℕ)) (2 * t) (t + 0) := by
          simpa using (hasDerivAt_pow 2 t)
        simpa using hf.comp_const_add t 0
      have hshiftCube : HasDerivAt (fun s : ℝ ↦ (t + s) ^ (3 : ℕ)) (3 * t ^ (2 : ℕ)) 0 := by
        have hf : HasDerivAt (fun x : ℝ ↦ x ^ (3 : ℕ)) (3 * t ^ (2 : ℕ)) (t + 0) := by
          simpa using (hasDerivAt_pow 3 t)
        simpa using hf.comp_const_add t 0
      have hshiftQuart : HasDerivAt (fun s : ℝ ↦ (t + s) ^ (4 : ℕ)) (4 * t ^ (3 : ℕ)) 0 := by
        have hf : HasDerivAt (fun x : ℝ ↦ x ^ (4 : ℕ)) (4 * t ^ (3 : ℕ)) (t + 0) := by
          simpa using (hasDerivAt_pow 4 t)
        simpa using hf.comp_const_add t 0
      have hconst :
          HasDerivAt (fun _ : ℝ ↦ 2 * (t ^ (2 : ℕ)) ^ (2 : ℕ)) 0 0 := by
        simpa using (hasDerivAt_const (x := (0 : ℝ)) (2 * (t ^ (2 : ℕ)) ^ (2 : ℕ)))
      have hnumRaw :
          HasDerivAt
            (fun s : ℝ ↦
              (((((2 * (t ^ (2 : ℕ)) ^ (2 : ℕ) + (-3 * t ^ (2 : ℕ) * (t + s) ^ (2 : ℕ))) +
                      (-t ^ (2 : ℕ) * (t + s))) +
                    2 * (t + s) ^ (4 : ℕ)) +
                  (-1) * (t + s) ^ (3 : ℕ)) +
                (t + s) ^ (2 : ℕ)))
            (0 + (-3 * t ^ (2 : ℕ)) * (2 * t) + (-t ^ (2 : ℕ)) * 1 + 2 * (4 * t ^ (3 : ℕ)) +
              (-1) * (3 * t ^ (2 : ℕ)) + 2 * t) 0 := by
        exact ((((hconst.add (hshiftSq.const_mul (-3 * t ^ (2 : ℕ)))).add
          (hshift.const_mul (-t ^ (2 : ℕ)))).add (hshiftQuart.const_mul 2)).add
          (hshiftCube.const_mul (-1))).add hshiftSq
      have hnumEq :
          numerator =
            (fun s : ℝ ↦
              (((((2 * (t ^ (2 : ℕ)) ^ (2 : ℕ) + (-3 * t ^ (2 : ℕ) * (t + s) ^ (2 : ℕ))) +
                      (-t ^ (2 : ℕ) * (t + s))) +
                    2 * (t + s) ^ (4 : ℕ)) +
                  (-1) * (t + s) ^ (3 : ℕ)) +
                (t + s) ^ (2 : ℕ))) := by
        funext s
        ring
      have hnumDer :
          0 + (-3 * t ^ (2 : ℕ)) * (2 * t) + (-t ^ (2 : ℕ)) * 1 + 2 * (4 * t ^ (3 : ℕ)) +
              (-1) * (3 * t ^ (2 : ℕ)) + 2 * t =
            2 * t * (1 - t) ^ (2 : ℕ) := by
        ring
      have hnum : HasDerivAt numerator
          (0 + (-3 * t ^ (2 : ℕ)) * (2 * t) + (-t ^ (2 : ℕ)) * 1 + 2 * (4 * t ^ (3 : ℕ)) +
            (-1) * (3 * t ^ (2 : ℕ)) + 2 * t) 0 := by
        simpa [hnumEq] using hnumRaw
      rw [hnumDer] at hnum
      exact hnum
    have hnumZero :
        numerator 0 = t ^ (2 : ℕ) * (1 - t) ^ (2 : ℕ) := by
      -- Evaluating the numerator at `s = 0` leaves the expected squared denominator factor.
      unfold numerator
      ring
    have hrecip :
        HasDerivAt (fun s : ℝ ↦ ((1 - (t + s)) ^ (2 : ℕ))⁻¹)
          (2 / (1 - t) ^ (3 : ℕ)) 0 :=
      shiftedReciprocalSquare_hasDerivAt ht
    have hprod :
        HasDerivAt
          (fun s : ℝ ↦ numerator s * (((1 - (t + s)) ^ (2 : ℕ))⁻¹))
          (2 * t / (1 - t)) 0 := by
      -- Combine the numerator and denominator derivatives, then clear the final scalar fraction.
      have hraw := hnum.mul hrecip
      rw [hnumZero] at hraw
      have hder :
          (2 * t * (1 - t) ^ (2 : ℕ)) * (((1 - (t + 0)) ^ (2 : ℕ))⁻¹) +
              t ^ (2 : ℕ) * (1 - t) ^ (2 : ℕ) * (2 / (1 - t) ^ (3 : ℕ)) =
            2 * t / (1 - t) := by
        simp
        field_simp [hden]
        ring
      rw [hder] at hraw
      exact hraw
    -- The leading `t²` term is constant, so the derivative is exactly the product derivative.
    change HasDerivAt
      ((fun _ : ℝ ↦ t ^ (2 : ℕ)) + fun s : ℝ ↦ numerator s * (((1 - (t + s)) ^ (2 : ℕ))⁻¹))
      (2 * t / (1 - t)) 0
    simpa using (hasDerivAt_const (x := (0 : ℝ)) (t ^ (2 : ℕ))).add hprod

/-- Helper for Chapter12 Exercise 12.7: the diagonal witness point has the explicit constraint
gradient from the source calculation. -/
theorem exercise127Constraint_gradient_diagPoint
    {t : ℝ} (ht : t ≠ 1) :
    gradient exercise127Constraint (exercise127DiagPoint t) =
      EuclideanSpace.single 0 ((2 * t + 1) / (1 - t)) +
        EuclideanSpace.single 1 (t * (1 - 4 * t) / (1 - t)) := by
  -- Read each gradient coordinate from the precompiled one-variable derivatives on the diagonal.
  rcases exercise127Constraint_diagCoordinateLineHasDerivAt ht with ⟨h0, h1⟩
  ext i
  fin_cases i
  · calc
      (gradient exercise127Constraint (exercise127DiagPoint t)) 0
          = deriv
              (fun s : ℝ ↦
                  exercise127Constraint
                  (exercise127DiagPoint t + s • EuclideanSpace.single 0 (1 : ℝ))) 0 := by
                simpa using
                  exercise127Constraint_coordinate_eq_lineDeriv (exercise127DiagPoint t) ht 0
      _ = (2 * t + 1) / (1 - t) := by
            simpa using h0.deriv
      _ = (((EuclideanSpace.single 0 ((2 * t + 1) / (1 - t)) +
              EuclideanSpace.single 1 (t * (1 - 4 * t) / (1 - t))) : Point) 0) := by
              simp
  · calc
      (gradient exercise127Constraint (exercise127DiagPoint t)) 1
          = deriv
              (fun s : ℝ ↦
                  exercise127Constraint
                  (exercise127DiagPoint t + s • EuclideanSpace.single 1 (1 : ℝ))) 0 := by
                simpa using
                  exercise127Constraint_coordinate_eq_lineDeriv (exercise127DiagPoint t) ht 1
      _ = t * (1 - 4 * t) / (1 - t) := by
            simpa using h1.deriv
      _ = (((EuclideanSpace.single 0 ((2 * t + 1) / (1 - t)) +
              EuclideanSpace.single 1 (t * (1 - 4 * t) / (1 - t))) : Point) 1) := by
              simp

/-- Helper for Chapter12 Exercise 12.7: the parabola witness point has the explicit constraint
gradient from the source calculation. -/
theorem exercise127Constraint_gradient_parabolaPoint
    {t : ℝ} (ht : t ≠ 1) :
    gradient exercise127Constraint (exercise127ParabolaPoint t) =
      EuclideanSpace.single 0 ((1 - 2 * t) / (1 - t)) +
        EuclideanSpace.single 1 (2 * t / (1 - t)) := by
  -- Read each gradient coordinate from the precompiled one-variable derivatives on the parabola.
  rcases exercise127Constraint_parabolaCoordinateLineHasDerivAt ht with ⟨h0, h1⟩
  ext i
  fin_cases i
  · calc
      (gradient exercise127Constraint (exercise127ParabolaPoint t)) 0
          = deriv
              (fun s : ℝ ↦
                  exercise127Constraint
                  (exercise127ParabolaPoint t + s • EuclideanSpace.single 0 (1 : ℝ))) 0 := by
                simpa using
                  exercise127Constraint_coordinate_eq_lineDeriv (exercise127ParabolaPoint t) ht 0
      _ = (1 - 2 * t) / (1 - t) := by
            simpa using h0.deriv
      _ = (((EuclideanSpace.single 0 ((1 - 2 * t) / (1 - t)) +
              EuclideanSpace.single 1 (2 * t / (1 - t))) : Point) 0) := by
              simp
  · calc
      (gradient exercise127Constraint (exercise127ParabolaPoint t)) 1
          = deriv
              (fun s : ℝ ↦
                  exercise127Constraint
                  (exercise127ParabolaPoint t + s • EuclideanSpace.single 1 (1 : ℝ))) 0 := by
                simpa using
                  exercise127Constraint_coordinate_eq_lineDeriv (exercise127ParabolaPoint t) ht 1
      _ = 2 * t / (1 - t) := by
            simpa using h1.deriv
      _ = (((EuclideanSpace.single 0 ((1 - 2 * t) / (1 - t)) +
              EuclideanSpace.single 1 (2 * t / (1 - t))) : Point) 1) := by
              simp

/-- Helper for Chapter12 Exercise 12.7: the concrete perpendicular vector to `g` is
`(-g₁, g₀)`. -/
noncomputable def exercise127Perp (g : Point) : Point :=
  WithLp.toLp 2 ![-(g 1), g 0]

/-- Helper for Chapter12 Exercise 12.7: the concrete perpendicular vector is orthogonal to `g`.
-/
theorem exercise127_inner_perp (g : Point) :
    inner ℝ (exercise127Perp g) g = 0 := by
  -- Compute the real inner product in coordinates and cancel the mixed terms.
  simp [exercise127Perp, PiLp.inner_apply, Fin.sum_univ_two]
  ring

/-- Helper for Chapter12 Exercise 12.7: in the plane, every vector orthogonal to `g` is a scalar
multiple of the perpendicular vector `(-g₁, g₀)` once `g₀ ≠ 0`. -/
theorem exercise127_eq_smul_perp_of_inner_eq_zero
    {g p : Point} (hg : g 0 ≠ 0) (hperp : inner ℝ p g = 0) :
    p = (p 1 / g 0) • exercise127Perp g := by
  -- Compare coordinates; the first one is forced by orthogonality, and the second is immediate.
  ext i
  fin_cases i
  · have hcoord : p 0 * g 0 + p 1 * g 1 = 0 := by
      simpa [PiLp.inner_apply, Fin.sum_univ_two, mul_comm, mul_left_comm, mul_assoc] using hperp
    have hdiv : p 0 = (-p 1 * g 1) / g 0 := by
      apply (eq_div_iff hg).2
      linarith
    simpa [exercise127Perp, div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using hdiv
  · simp [exercise127Perp, hg]

/-- Helper for Chapter12 Exercise 12.7: for the single-constraint Jacobian, the adjoint equation
`A(x)ᵀ p = 0` is exactly the scalar orthogonality condition to `∇c(x)`. -/
theorem exercise127ConstraintJacobian_adjoint_eq_zero_iff
    (x p : Point) :
    (exercise127ConstraintJacobian x).adjoint p = 0 ↔
      inner ℝ p (gradient exercise127Constraint x) = 0 := by
  -- The adjoint has only one multiplier coordinate, so the vector equation is scalar.
  rw [exercise127ConstraintJacobian_adjoint_apply]
  constructor
  · intro h
    have h0 := congrArg (fun q : Multiplier ↦ q 0) h
    simpa using h0
  · intro h
    ext i
    fin_cases i
    simpa [h]

/-- Helper for Chapter12 Exercise 12.7: if the first gradient coordinate is nonzero, the
perpendicular generator parametrizes the kernel of the single-constraint Jacobian. -/
theorem exercise127IsReducedNullMap_perp
    {x : Point} (hx0 : (gradient exercise127Constraint x) 0 ≠ 0) :
    IsReducedNullMap
      (exercise127ConstraintJacobian x)
      (((EuclideanSpace.proj 0 : Reduced →L[ℝ] ℝ).smulRight
        (exercise127Perp (gradient exercise127Constraint x)) : Reduced →L[ℝ] Point)) := by
  -- Package the one-dimensional kernel by the explicit perpendicular basis vector.
  refine ⟨?_, ?_⟩
  · intro u
    rw [exercise127ConstraintJacobian_adjoint_eq_zero_iff]
    rw [ContinuousLinearMap.smulRight_apply, inner_smul_left, exercise127_inner_perp]
    ring
  · intro p hp
    refine ⟨EuclideanSpace.single 0 (p 1 / (gradient exercise127Constraint x) 0), ?_⟩
    rw [ContinuousLinearMap.smulRight_apply]
    simpa using
      (exercise127_eq_smul_perp_of_inner_eq_zero hx0
        ((exercise127ConstraintJacobian_adjoint_eq_zero_iff x p).1 hp)).symm

/-- Helper for Chapter12 Exercise 12.7: the concrete reduced-space generator at witness stage
`k` is the perpendicular to the stage constraint gradient. -/
noncomputable def exercise127WitnessZ (ε : ℝ) (k : ℕ) : Reduced →L[ℝ] Point :=
  ((EuclideanSpace.proj 0 : Reduced →L[ℝ] ℝ).smulRight
    (exercise127Perp (gradient exercise127Constraint (exercise127WitnessPath ε k))))

/-- Helper for Chapter12 Exercise 12.7: the concrete reduced Hessian model at witness stage `k`
is the scalar multiple of the identity that forces the one-dimensional reduced equation. -/
noncomputable def exercise127WitnessB (ε : ℝ) (k : ℕ) : Reduced →L[ℝ] Reduced :=
  ((-(((exercise127WitnessZ ε k).adjoint
        (gradient exercise127Problem.objective (exercise127WitnessPath ε k))) 0) /
      (((exercise127WitnessZ ε k).adjoint (exercise127WitnessDirection ε k)) 0)) •
    ContinuousLinearMap.id ℝ Reduced)

/-- Helper for Chapter12 Exercise 12.7: when `t < 1`, the slow update
`t' = exercise127SlowStep t` satisfies the scalar linearized-constraint identity used on the
parabola tail. -/
theorem exercise127SlowStep_linearizedConstraintIdentity
    {t : ℝ} (ht : t < 1) :
    let t' := exercise127SlowStep t
    ((1 - 2 * t) / (1 - t)) * (t' ^ (2 : ℕ) - t ^ (2 : ℕ)) +
      (2 * t / (1 - t)) * (t' - t) = -2 * t ^ (2 : ℕ) := by
  let t' := exercise127SlowStep t
  have hden : 1 - t ≠ 0 := by nlinarith
  have hquad : (1 - 2 * t) * t' ^ (2 : ℕ) + 2 * t * t' = t ^ (2 : ℕ) := by
    -- Unfold the slow step once; after clearing the denominator, only `sqrt^2 = 2 - 2 t`
    -- remains.
    dsimp [t', exercise127SlowStep]
    have hsqrt :
        Real.sqrt (2 * (1 - t)) ^ (2 : ℕ) = 2 * (1 - t) := by
      have hnonneg : 0 ≤ 2 * (1 - t) := by nlinarith
      simpa [pow_two] using Real.sq_sqrt hnonneg
    field_simp
    have hsquare :
        (1 + Real.sqrt (2 * (1 - t))) ^ (2 : ℕ) =
          3 - 2 * t + 2 * Real.sqrt (2 * (1 - t)) := by
      calc
        (1 + Real.sqrt (2 * (1 - t))) ^ (2 : ℕ)
            = 1 + 2 * Real.sqrt (2 * (1 - t)) + (Real.sqrt (2 * (1 - t))) ^ (2 : ℕ) := by
                ring
        _ = 3 - 2 * t + 2 * Real.sqrt (2 * (1 - t)) := by
              rw [hsqrt]
              ring
    rw [hsquare]
    ring
  dsimp [t']
  -- Repackage the linearized constraint into a single scalar numerator and insert `hquad`.
  have hrewrite :
      ((1 - 2 * t) / (1 - t)) *
            (exercise127SlowStep t ^ (2 : ℕ) - t ^ (2 : ℕ)) +
          (2 * t / (1 - t)) * (exercise127SlowStep t - t) =
        ((1 - 2 * t) * exercise127SlowStep t ^ (2 : ℕ) + 2 * t * exercise127SlowStep t -
            (3 - 2 * t) * t ^ (2 : ℕ)) /
          (1 - t) := by
    field_simp [hden]
    ring
  rw [hrewrite, hquad]
  field_simp [hden]
  ring

/-- Helper for Chapter12 Exercise 12.7: the explicit witness stage data satisfy the reduced
Hessian step conditions at every iterate. -/
theorem exercise127WitnessStage_isReducedHessianStep
    {ε : ℝ} (hε : 0 < ε) (hεSmall : ε < 1 / 8) :
    ∀ k : ℕ,
      exercise127DenominatorSafe (exercise127WitnessPath ε k) ∧
        IsReducedHessianStep
          (gradient exercise127Problem.objective (exercise127WitnessPath ε k))
          (exercise127ConstraintJacobian (exercise127WitnessPath ε k))
          (exercise127Problem.constraintVector (exercise127WitnessPath ε k))
          (exercise127WitnessB ε k)
          (exercise127WitnessZ ε k)
          (exercise127WitnessDirection ε k) := by
  intro k
  cases k with
  | zero =>
      have hεNe : ε ≠ 1 := by
        nlinarith
      have hden : 1 - ε ≠ 0 := sub_ne_zero.mpr hεNe.symm
      have hsafe : exercise127DenominatorSafe (exercise127WitnessPath ε 0) := by
        simpa [exercise127WitnessPath, exercise127DenominatorSafe, exercise127DiagPoint] using hεNe
      have hgrad :
          gradient exercise127Constraint (exercise127WitnessPath ε 0) =
            EuclideanSpace.single 0 ((2 * ε + 1) / (1 - ε)) +
              EuclideanSpace.single 1 (ε * (1 - 4 * ε) / (1 - ε)) := by
        simpa [exercise127WitnessPath] using exercise127Constraint_gradient_diagPoint (t := ε) hεNe
      have hgrad0Ne :
          (gradient exercise127Constraint (exercise127WitnessPath ε 0)) 0 ≠ 0 := by
        rw [hgrad]
        simp
        constructor <;> nlinarith
      have hdirInner :
          inner ℝ (exercise127WitnessDirection ε 0)
              (exercise127Perp (gradient exercise127Constraint (exercise127WitnessPath ε 0))) =
            ε ^ (2 : ℕ) * (1 - 4 * ε) := by
        -- Rewrite the reduced direction against the diagonal perpendicular vector and simplify.
        rw [exercise127WitnessPath, exercise127Constraint_gradient_diagPoint hεNe]
        simp [PiLp.inner_apply, Fin.sum_univ_two, exercise127WitnessDirection,
          exercise127WitnessPath, exercise127TailSeq, exercise127DiagPoint, exercise127ParabolaPoint,
          exercise127Perp, pow_two]
        field_simp [hden]
        ring_nf
      have hdirNe :
          inner ℝ (exercise127WitnessDirection ε 0)
              (exercise127Perp (gradient exercise127Constraint (exercise127WitnessPath ε 0))) ≠ 0 := by
        rw [hdirInner]
        refine mul_ne_zero ?_ ?_
        · exact pow_ne_zero 2 (by linarith : ε ≠ 0)
        · nlinarith
      have hconstraintScalar :
          inner ℝ (exercise127WitnessDirection ε 0)
              (gradient exercise127Constraint (exercise127WitnessPath ε 0)) =
            -exercise127Constraint (exercise127WitnessPath ε 0) := by
        -- The diagonal stage equation is a one-line scalar computation after rewriting.
        rw [exercise127WitnessPath, exercise127Constraint_gradient_diagPoint hεNe,
          exercise127Constraint_diagPoint ε hεNe]
        simp [PiLp.inner_apply, Fin.sum_univ_two, exercise127WitnessDirection,
          exercise127WitnessPath, exercise127TailSeq, exercise127DiagPoint, exercise127ParabolaPoint,
          pow_two]
        field_simp [hden]
        ring_nf
      refine ⟨hsafe, ?_⟩
      refine ⟨?_, ?_, ?_⟩
      · -- The diagonal reduced-space generator is the perpendicular kernel parametrization.
        simpa [exercise127WitnessPath, exercise127WitnessZ, hgrad] using
          (exercise127IsReducedNullMap_perp
            (x := exercise127WitnessPath ε 0) hgrad0Ne)
      · -- The reduced-space operator `exercise127WitnessB ε 0` is defined to solve the
        -- one-dimensional reduced equation exactly.
        rw [exercise127WitnessB, exercise127WitnessZ, exercise127ReducedGenerator_adjoint_apply,
          exercise127ReducedGenerator_adjoint_apply]
        simpa using
          (exercise127ReducedIdentity_smul_single
            (a := inner ℝ (gradient exercise127Problem.objective (exercise127WitnessPath ε 0))
              (exercise127Perp (gradient exercise127Constraint (exercise127WitnessPath ε 0))))
            (b := inner ℝ (exercise127WitnessDirection ε 0)
              (exercise127Perp (gradient exercise127Constraint (exercise127WitnessPath ε 0))))
            hdirNe)
      · -- Rewrite the Jacobian adjoint to the scalar inner product and use the diagonal
        -- witness-point constraint identity.
        ext i
        fin_cases i
        simp [exercise127ConstraintJacobian_adjoint_apply, exercise127Problem_constraintVector_apply,
          hconstraintScalar]
  | succ k =>
      set t := exercise127TailSeq ε k
      have htPos : 0 < t := by
        simpa [t] using (exercise127TailSeq_pos_lt_eighth hε hεSmall k).1
      have htSmall : t < 1 / 8 := by
        simpa [t] using (exercise127TailSeq_pos_lt_eighth hε hεSmall k).2
      have htOne : t < 1 := by
        nlinarith
      have htNe : t ≠ 1 := by
        nlinarith
      have hden : 1 - t ≠ 0 := sub_ne_zero.mpr htNe.symm
      set t' := exercise127SlowStep t
      have ht'Pos : 0 < t' := by
        simpa [t'] using exercise127SlowStep_pos htPos htOne
      have ht'Lt : t' < t := by
        simpa [t'] using exercise127SlowStep_lt_self htPos htOne
      have hsafe : exercise127DenominatorSafe (exercise127WitnessPath ε (k + 1)) := by
        simpa [exercise127WitnessPath, exercise127DenominatorSafe, exercise127ParabolaPoint, t]
          using htNe
      have hgrad :
          gradient exercise127Constraint (exercise127WitnessPath ε (k + 1)) =
            EuclideanSpace.single 0 ((1 - 2 * t) / (1 - t)) +
              EuclideanSpace.single 1 (2 * t / (1 - t)) := by
        simpa [exercise127WitnessPath, t] using
          exercise127Constraint_gradient_parabolaPoint (t := t) htNe
      have hgrad0Ne :
          (gradient exercise127Constraint (exercise127WitnessPath ε (k + 1))) 0 ≠ 0 := by
        rw [hgrad]
        simp
        constructor <;> nlinarith
      have hdirInner :
          inner ℝ (exercise127WitnessDirection ε (k + 1))
              (exercise127Perp (gradient exercise127Constraint (exercise127WitnessPath ε (k + 1)))) =
            ((t' - t) * (1 - 2 * t - 2 * t * (t' + t))) / (1 - t) := by
        -- Rewrite the reduced direction against the tail perpendicular vector and simplify.
        rw [exercise127WitnessPath, exercise127Constraint_gradient_parabolaPoint htNe]
        simp [PiLp.inner_apply, Fin.sum_univ_two, exercise127WitnessDirection,
          exercise127WitnessPath, exercise127TailSeq, exercise127ParabolaPoint,
          exercise127Perp, t, t', pow_two]
        field_simp [hden]
        ring_nf
      have hshapePos : 0 < 1 - 2 * t - 2 * t * (t' + t) := by
        nlinarith
      have hdirNe :
          inner ℝ (exercise127WitnessDirection ε (k + 1))
              (exercise127Perp (gradient exercise127Constraint (exercise127WitnessPath ε (k + 1)))) ≠
            0 := by
        rw [hdirInner]
        refine div_ne_zero ?_ hden
        refine mul_ne_zero ?_ ?_
        · nlinarith
        · nlinarith
      have hconstraintScalar :
          inner ℝ (exercise127WitnessDirection ε (k + 1))
              (gradient exercise127Constraint (exercise127WitnessPath ε (k + 1))) =
            -exercise127Constraint (exercise127WitnessPath ε (k + 1)) := by
        -- The parabola tail uses the precompiled linearized-constraint identity for `t'`.
        rw [exercise127WitnessPath, exercise127Constraint_gradient_parabolaPoint htNe,
          exercise127Constraint_parabolaPoint t htNe]
        simp [PiLp.inner_apply, Fin.sum_univ_two, exercise127WitnessDirection,
          exercise127WitnessPath, exercise127TailSeq, exercise127ParabolaPoint,
          t, t', pow_two]
        simpa [t, pow_two] using exercise127SlowStep_linearizedConstraintIdentity (t := t) htOne
      refine ⟨hsafe, ?_⟩
      refine ⟨?_, ?_, ?_⟩
      · -- The parabola reduced-space generator is the perpendicular kernel parametrization.
        simpa [exercise127WitnessPath, exercise127WitnessZ, hgrad, t] using
          (exercise127IsReducedNullMap_perp
            (x := exercise127WitnessPath ε (k + 1)) hgrad0Ne)
      · -- The reduced-space operator `exercise127WitnessB ε (k + 1)` is defined to solve the
        -- one-dimensional reduced equation exactly.
        rw [exercise127WitnessB, exercise127WitnessZ, exercise127ReducedGenerator_adjoint_apply,
          exercise127ReducedGenerator_adjoint_apply]
        simpa using
          (exercise127ReducedIdentity_smul_single
            (a := inner ℝ (gradient exercise127Problem.objective (exercise127WitnessPath ε (k + 1)))
              (exercise127Perp
                (gradient exercise127Constraint (exercise127WitnessPath ε (k + 1)))))
            (b := inner ℝ (exercise127WitnessDirection ε (k + 1))
              (exercise127Perp
                (gradient exercise127Constraint (exercise127WitnessPath ε (k + 1)))))
            hdirNe)
      · -- Rewrite the Jacobian adjoint to the scalar inner product and use the tail
        -- linearized-constraint identity.
        ext i
        fin_cases i
        simp [exercise127ConstraintJacobian_adjoint_apply, exercise127Problem_constraintVector_apply,
          hconstraintScalar]

/-- Helper for Chapter12 Exercise 12.7: the explicit witness path converges to `(0, 0)` in the
one-fast-one-slow sense. -/
theorem exercise127WitnessPath_hasOneFastOneSlowConvergence
    {ε : ℝ} (hε : 0 < ε) (hεSmall : ε < 1 / 8) :
    HasOneFastOneSlowConvergenceTo (exercise127WitnessPath ε) exercise127Solution := by
  refine ⟨?_, ?_⟩
  · -- Ignore the exceptional initial point and pass to the parabola tail.
    have hparabola :
        Tendsto (fun k : ℕ ↦ exercise127ParabolaPoint (exercise127TailSeq ε k))
          atTop (nhds exercise127Solution) := by
      have hcont : Continuous exercise127ParabolaPoint := by
        -- The parabola parametrization is a continuous scalar-to-point map.
        unfold exercise127ParabolaPoint
        fun_prop
      have hzero : exercise127ParabolaPoint 0 = exercise127Solution := by
        simp [exercise127ParabolaPoint, exercise127Solution]
      change Tendsto (exercise127ParabolaPoint ∘ exercise127TailSeq ε)
        atTop (nhds exercise127Solution)
      simpa [hzero] using
        hcont.continuousAt.tendsto.comp (exercise127TailSeq_tendsto_zero hε hεSmall)
    have hshift :
        Tendsto (fun k : ℕ ↦ exercise127WitnessPath ε (k + 1))
          atTop (nhds exercise127Solution) := by
      simpa [exercise127WitnessPath, Nat.add_comm] using hparabola
    exact (Filter.tendsto_add_atTop_iff_nat 1).1 hshift
  · -- From stage `1` onward, the first-coordinate error is exactly the square of the second.
    refine Asymptotics.IsBigO.of_bound 1 ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with k hk
    rcases Nat.exists_eq_add_of_lt hk with ⟨n, rfl⟩
    simp [exercise127WitnessPath, exercise127ParabolaPoint, exercise127Solution, pow_two,
      one_mul, abs_mul, abs_pow]

#print axioms exercise127LinearGap
#print axioms exercise127NonlinearGap
#print axioms exercise127Objective
#print axioms exercise127Constraint
#print axioms exercise127Problem
#print axioms exercise127ConstraintJacobian
#print axioms exercise127InitialPoint
#print axioms exercise127Iterates
#print axioms exercise127Solution

/-- Chapter12 Exercise 12.7: there is a threshold `δ > 0` such that whenever
`0 < ε < δ`, there exist concrete stage directions `d_k`, reduced-Hessian operators `B_k`, and
reduced-space maps `Z_k` for the Exercise 12.7 process started from
`exercise127InitialPoint ε = (ε, ε)` such that each stage point `x_k` stays in the source
domain `x_k 1 ≠ 1` and each stage direction satisfies the chapter's canonical
`IsReducedHessianStep` owner specialized to the concrete equality-constrained owner
`exercise127Problem`, using the source-facing single-constraint Jacobian owner
`exercise127ConstraintJacobian` for the linearized constraint map, so the reduced-null-map
condition on each `Z_k` is carried by that canonical owner.
The induced iterate sequence `exercise127Iterates ε d` then converges to
`exercise127Solution = (0, 0)`, and the first coordinate error is `O` of the square of the
second coordinate error, expressed by `HasOneFastOneSlowConvergenceTo`. -/
theorem exercise127_twoSidedReducedHessianIterates_convergeOneFastOneSlow
    :
    ∃ δ > 0,
      ∀ ε : ℝ, 0 < ε → ε < δ →
        ∃ d : ℕ → Point,
          ∃ B : ℕ → Reduced →L[ℝ] Reduced,
            ∃ Z : ℕ → Reduced →L[ℝ] Point,
              (∀ k : ℕ,
                exercise127DenominatorSafe (exercise127Iterates ε d k) ∧
                  IsReducedHessianStep
                    (gradient exercise127Problem.objective (exercise127Iterates ε d k))
                    (exercise127ConstraintJacobian (exercise127Iterates ε d k))
                    (exercise127Problem.constraintVector (exercise127Iterates ε d k))
                    (B k)
                    (Z k)
                    (d k)) ∧
                HasOneFastOneSlowConvergenceTo
                  (exercise127Iterates ε d)
                  exercise127Solution := by
  refine ⟨1 / 8, by norm_num, ?_⟩
  intro ε hε hεδ
  refine ⟨exercise127WitnessDirection ε, exercise127WitnessB ε, exercise127WitnessZ ε, ?_, ?_⟩
  · -- The witness stage data were constructed exactly to satisfy the reduced-Hessian equations.
    intro k
    simpa [exercise127Iterates_witnessDirection_eq ε] using
      exercise127WitnessStage_isReducedHessianStep hε hεδ k
  · -- Transport the asymptotic statement from the witness path to the iterate sequence.
    simpa [exercise127Iterates_witnessDirection_eq ε] using
      exercise127WitnessPath_hasOneFastOneSlowConvergence hε hεδ

end
