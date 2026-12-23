/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Matrix.Basic
import Mathlib.Order.Filter.Extr
import SunYuanOptimizationTheoryMethods.Chapter01.Definition_1_5_extra_2
import SunYuanOptimizationTheoryMethods.Chapter13.Remark_13_1_extra_1
import SunYuanOptimizationTheoryMethods.Chapter14.Algorithm_14_7_1

noncomputable section

open Filter
open scoped SunYuanFirstOrder

local notation "Point" => EuclideanSpace ℝ (Fin 2)

-- Domain-style sampling:
-- * primary domain: norm-parametric composite nonsmooth trust-region methods on Euclidean space,
--   specialized here to the `ℓ∞` trust-region constraint from Exercise 14.10;
-- * inspected upstream owners in the minimal closure:
--   `linftyNorm`,
--   `trustRegionPenaltyFeasibleSet`,
--   `CompositeNonsmoothOptimizationProblem`,
--   `compositeNonsmoothJacobianTranspose`,
--   `DF[problem](x, d)`,
--   `compositeNonsmoothTrustRegionModel`,
--   `trustRegionPredictedReduction`,
--   `IsCompositeNonsmoothTrustRegionSolution`,
--   `CompositeNonsmoothTrustRegionMethod`,
--   `IsCompositeNonsmoothAcceptedStepMultiplier`,
--   and mathlib's `IsMinOn`;
-- * source-facing data kept local: the two smooth branches, the outer `max`, the explicit
--   source Hessian matrices, and the initial point/radius;
-- * bridge/view layer in this file: the exercise specializes the Chapter 14.7 method owner to
--   `ρ = linftyNorm`, `problem = exercise1410Problem eps`, and the source initial data;
-- * core/canonical owners reused: the Chapter 14 composite-problem/model/method API, the
--   Chapter 13 trust-region feasible-set owner, and the Chapter 01 `linftyNorm` owner.
-- Primitive data are the branch map, outer `max`, and component Hessians. The Jacobian,
-- directional-value, `DF`, the trust-region subproblem predicate, the trust-region method API,
-- and the `ℓ∞` feasible-set surface are derived from those owners rather than stored as parallel
-- local definitions.

/-- The objective from Chapter14 Exercise 14.10 is
`x ↦ max {1 + x₁ - x₂^2, 1 - x₁ + (1 + eps) * x₂^2}` on `ℝ^2`. -/
def exercise1410Objective (eps : ℝ) (x : Point) : ℝ :=
  max
    (1 + x 0 - (x 1) ^ (2 : ℕ))
    (1 - x 0 + (1 + eps) * (x 1) ^ (2 : ℕ))

/-- Unfolding `exercise1410Objective eps x` gives the source maximum formula. -/
theorem exercise1410Objective_eq
    (eps : ℝ) (x : Point) :
    exercise1410Objective eps x =
      max
        (1 + x 0 - (x 1) ^ (2 : ℕ))
        (1 - x 0 + (1 + eps) * (x 1) ^ (2 : ℕ)) := by
  -- The objective is defined by exactly this maximum expression.
  rfl

/-- At the origin, the objective value from Chapter14 Exercise 14.10 is `1`. -/
theorem exercise1410Objective_zero (eps : ℝ) :
    exercise1410Objective eps (0 : Point) = 1 := by
  -- Both smooth branches equal `1` at the origin, so the outer maximum is `1`.
  simp [exercise1410Objective]

/-- The first smooth branch in Chapter14 Exercise 14.10 is `x ↦ 1 + x₁ - x₂^2`. -/
def exercise1410FirstBranch (x : Point) : ℝ :=
  1 + x 0 - (x 1) ^ (2 : ℕ)

/-- The second smooth branch in Chapter14 Exercise 14.10 is
`x ↦ 1 - x₁ + (1 + eps) * x₂^2`. -/
def exercise1410SecondBranch (eps : ℝ) (x : Point) : ℝ :=
  1 - x 0 + (1 + eps) * (x 1) ^ (2 : ℕ)

/-- The outer function for the Exercise 14.10 composite objective is the coordinatewise maximum
on `ℝ²`. -/
def exercise1410OuterMax (y : Point) : ℝ :=
  max (y 0) (y 1)

/-- The smooth map for Exercise 14.10 packages the two branch functions whose outer maximum is the
objective. -/
def exercise1410SmoothMap (eps : ℝ) (x : Point) : Point :=
  !₂[exercise1410FirstBranch x, exercise1410SecondBranch eps x]

/-- Unfolding `exercise1410Objective eps x` through the explicit two-branch composite data gives
`exercise1410OuterMax (exercise1410SmoothMap eps x)`. -/
theorem exercise1410Objective_eq_outerMax_smoothMap
    (eps : ℝ) (x : Point) :
    exercise1410Objective eps x =
      exercise1410OuterMax (exercise1410SmoothMap eps x) := by
  -- Expanding the branch package turns the source objective into the outer maximum.
  rfl

/-- Helper for Chapter14 Exercise 14.10: the first smooth branch is `C²` because it is a
polynomial in the coordinate projections. -/
theorem exercise1410FirstBranch_contDiff :
    ContDiff ℝ 2 exercise1410FirstBranch := by
  -- The first branch combines a constant, one coordinate, and a squared coordinate.
  change ContDiff ℝ 2 (fun x : Point ↦ 1 + x.ofLp 0 - x.ofLp 1 ^ (2 : ℕ))
  simpa [exercise1410FirstBranch] using
    (contDiff_const.add
      (contDiff_piLp_apply (p := (2 : ENNReal)) (i := (0 : Fin 2)))).sub
      ((contDiff_piLp_apply (p := (2 : ENNReal)) (i := (1 : Fin 2))).pow 2)

/-- Helper for Chapter14 Exercise 14.10: the second smooth branch is `C²` because it is again a
quadratic polynomial in the coordinate projections. -/
theorem exercise1410SecondBranch_contDiff (eps : ℝ) :
    ContDiff ℝ 2 (exercise1410SecondBranch eps) := by
  -- The second branch is affine in `x 0` plus a constant multiple of `(x 1)^2`.
  change ContDiff ℝ 2 (fun x : Point ↦ 1 - x.ofLp 0 + (1 + eps) * x.ofLp 1 ^ (2 : ℕ))
  simpa [exercise1410SecondBranch] using
    (contDiff_const.sub
      (contDiff_piLp_apply (p := (2 : ENNReal)) (i := (0 : Fin 2)))).add
      (contDiff_const.mul
        ((contDiff_piLp_apply (p := (2 : ENNReal)) (i := (1 : Fin 2))).pow 2))

/-- Helper for Chapter14 Exercise 14.10: the packaged two-branch smooth map is continuously
differentiable. -/
theorem exercise1410SmoothMap_contDiff (eps : ℝ) :
    ContDiff ℝ 1 (exercise1410SmoothMap eps) := by
  -- A `PiLp` map is `C¹` once each coordinate branch is `C¹`.
  refine contDiff_piLp' (p := (2 : ENNReal)) ?_
  intro i
  fin_cases i
  · exact exercise1410FirstBranch_contDiff.of_le (by norm_num)
  · exact (exercise1410SecondBranch_contDiff eps).of_le (by norm_num)

/-- Helper for Chapter14 Exercise 14.10: the outer coordinatewise maximum is convex on `ℝ²`. -/
theorem exercise1410OuterMax_convex :
    ConvexOn ℝ Set.univ exercise1410OuterMax := by
  -- Each coordinate of the convex combination is bounded by the corresponding convex
  -- combination of the two coordinate maxima.
  refine ⟨convex_univ, ?_⟩
  intro x hx y hy a b ha hb hab
  dsimp [exercise1410OuterMax]
  apply max_le
  · nlinarith [le_max_left (x 0) (x 1), le_max_left (y 0) (y 1)]
  · nlinarith [le_max_right (x 0) (x 1), le_max_right (y 0) (y 1)]

/-- Exercise 14.10 as a composite nonsmooth optimization problem with smooth map
`exercise1410SmoothMap eps` and outer function `exercise1410OuterMax`. -/
def exercise1410Problem (eps : ℝ) : CompositeNonsmoothOptimizationProblem 2 2 where
  smoothMap := exercise1410SmoothMap eps
  outerFunction := exercise1410OuterMax
  smoothMap_contDiff := exercise1410SmoothMap_contDiff eps
  outerFunction_convex := exercise1410OuterMax_convex

/-- Evaluating the canonical composite-problem owner for Exercise 14.10 recovers the source
objective. -/
@[simp] theorem exercise1410Problem_apply
    (eps : ℝ) (x : Point) :
    exercise1410Problem eps x = exercise1410Objective eps x := by
  simpa [exercise1410Problem] using (exercise1410Objective_eq_outerMax_smoothMap eps x).symm

/-- Helper for Chapter14 Exercise 14.10: each coordinate projection on `Point` has the expected
Fréchet derivative. -/
private theorem exercise1410PointCoord_hasFDerivAt (x : Point) (i : Fin 2) :
    HasFDerivAt
      (fun y : Point ↦ y i)
      (PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) i : Point →L[ℝ] ℝ) x := by
  -- The coordinate projections on `Point` are continuous linear maps.
  simpa using (PiLp.hasFDerivAt_apply (p := 2) x i)

/-- Helper for Chapter14 Exercise 14.10: the squared second coordinate has the expected
Fréchet derivative. -/
private theorem exercise1410SecondCoordSq_hasFDerivAt (x : Point) :
    HasFDerivAt
      (fun y : Point ↦ y 1 ^ (2 : ℕ))
      (((2 : ℝ) * x 1) • (PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 1 : Point →L[ℝ] ℝ)) x := by
  -- Differentiate the coordinate square directly with the power rule.
  simpa using (exercise1410PointCoord_hasFDerivAt x 1).pow 2

/-- Helper for Chapter14 Exercise 14.10: the first smooth branch has the explicit derivative row
`[1, -2 * x₂]`. -/
theorem exercise1410FirstBranch_hasFDerivAt (x : Point) :
    HasFDerivAt
      ((fun y : Point ↦ 1 + y.ofLp 0) - fun y : Point ↦ y.ofLp 1 ^ (2 : ℕ))
      ((PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 0 : Point →L[ℝ] ℝ) -
        (((2 : ℝ) * x.ofLp 1) • (PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 1 : Point →L[ℝ] ℝ))) x := by
  let coord0 : Point →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 0
  let coord1 : Point →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 1
  have hy0 : HasFDerivAt (fun y : Point ↦ y 0) coord0 x := by
    simpa [coord0] using exercise1410PointCoord_hasFDerivAt x 0
  have hsq : HasFDerivAt (fun y : Point ↦ y 1 ^ (2 : ℕ)) (((2 : ℝ) * x 1) • coord1) x := by
    simpa [coord1] using exercise1410SecondCoordSq_hasFDerivAt x
  -- Differentiate the affine first coordinate and subtract the quadratic second coordinate.
  exact (hy0.const_add (1 : ℝ)).sub hsq

/-- Helper for Chapter14 Exercise 14.10: the second smooth branch has the explicit derivative row
`[-1, 2 * (1 + eps) * x₂]`. -/
theorem exercise1410SecondBranch_hasFDerivAt (eps : ℝ) (x : Point) :
    HasFDerivAt
      ((fun y : Point ↦ 1 + -y.ofLp 0) + fun y : Point ↦ (1 + eps) * y.ofLp 1 ^ (2 : ℕ))
      (-(PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 0 : Point →L[ℝ] ℝ) +
        (((2 : ℝ) * (1 + eps) * x.ofLp 1) •
          (PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 1 : Point →L[ℝ] ℝ))) x := by
  let coord0 : Point →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 0
  let coord1 : Point →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 1
  have hy0 : HasFDerivAt (fun y : Point ↦ y 0) coord0 x := by
    simpa [coord0] using exercise1410PointCoord_hasFDerivAt x 0
  have hquad :
      HasFDerivAt
        (fun y : Point ↦ (1 + eps) * (y 1) ^ (2 : ℕ))
        ((1 + eps) • (((2 : ℝ) * x 1) • coord1)) x := by
    -- Scale the quadratic coordinate derivative by the branch coefficient.
    simpa [coord1] using (exercise1410SecondCoordSq_hasFDerivAt x).const_mul (1 + eps)
  have hRaw :
      HasFDerivAt
        ((fun y : Point ↦ 1 + -y.ofLp 0) + fun y : Point ↦ (1 + eps) * y.ofLp 1 ^ (2 : ℕ))
        (-coord0 + (1 + eps) • (((2 : ℝ) * x 1) • coord1)) x := by
    -- Reassemble the affine and quadratic parts in the source order before normalizing.
    exact ((hy0.neg).const_add (1 : ℝ)).add hquad
  -- Normalize the scalar coefficient so the later Jacobian matrix uses the source entry exactly.
  simpa [coord0, coord1, smul_smul, mul_assoc, mul_left_comm, mul_comm, add_assoc, add_comm,
    add_left_comm] using hRaw

/-- Helper for Chapter14 Exercise 14.10: the packaged smooth map has the explicit Jacobian matrix
`[[1, -2 * x₂], [-1, 2 * (1 + eps) * x₂]]`. -/
private theorem exercise1410SmoothMap_hasFDerivAtJacobian (eps : ℝ) (x : Point) :
    HasFDerivAt (exercise1410SmoothMap eps)
      (Matrix.toEuclideanLin
        !![(1 : ℝ), -(2 * x 1); -1, 2 * (1 + eps) * x 1]).toContinuousLinearMap x := by
  let D : Point →L[ℝ] Point :=
    (Matrix.toEuclideanLin
      !![(1 : ℝ), -(2 * x 1); -1, 2 * (1 + eps) * x 1]).toContinuousLinearMap
  let rho : Point → Fin 2 → ℝ :=
    fun y ↦ ![exercise1410FirstBranch y, exercise1410SecondBranch eps y]
  let iso : Point ≃L[ℝ] (Fin 2 → ℝ) :=
    PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)
  let coord0 : Point →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 0
  let coord1 : Point →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 1
  have hproj0 :
      (ContinuousLinearMap.proj 0).comp ((iso : Point →L[ℝ] (Fin 2 → ℝ)).comp D) =
        coord0 - (((2 : ℝ) * x 1) • coord1) := by
    -- The first derivative row reads off the source coefficients `[1, -2 * x₂]`.
    ext v
    have hv0 : Matrix.vecHead v.ofLp = v.ofLp 0 := rfl
    have hv1 : Matrix.vecHead (Matrix.vecTail v.ofLp) = v.ofLp 1 := rfl
    simp [D, iso, coord0, coord1, hv0, hv1, Matrix.toEuclideanLin, Matrix.toLpLin_apply]
    ring
  have hproj1 :
      (ContinuousLinearMap.proj 1).comp ((iso : Point →L[ℝ] (Fin 2 → ℝ)).comp D) =
        -coord0 + (((2 : ℝ) * (1 + eps) * x 1) • coord1) := by
    -- The second derivative row reads off the source coefficients `[-1, 2 * (1 + eps) * x₂]`.
    ext v
    have hv0 : Matrix.vecHead v.ofLp = v.ofLp 0 := rfl
    have hv1 : Matrix.vecHead (Matrix.vecTail v.ofLp) = v.ofLp 1 := rfl
    simp [D, iso, coord0, coord1, hv0, hv1, Matrix.toEuclideanLin, Matrix.toLpLin_apply]
  have hrho : HasFDerivAt rho ((iso : Point →L[ℝ] (Fin 2 → ℝ)).comp D) x := by
    -- Package the two scalar branch derivatives with `hasFDerivAt_pi'`.
    rw [hasFDerivAt_pi']
    intro i
    fin_cases i
    · refine
        ((exercise1410FirstBranch_hasFDerivAt x).congr_fderiv hproj0.symm).congr_of_eventuallyEq
          ?_
      filter_upwards with y
      simp [rho, exercise1410FirstBranch, sub_eq_add_neg]
    · have hBranch :
          HasFDerivAt
            ((fun y : Point ↦ 1 + -y.ofLp 0) + fun y : Point ↦ (1 + eps) * y.ofLp 1 ^ (2 : ℕ))
            ((ContinuousLinearMap.proj 1).comp ((iso : Point →L[ℝ] (Fin 2 → ℝ)).comp D)) x := by
        exact (exercise1410SecondBranch_hasFDerivAt eps x).congr_fderiv hproj1.symm
      refine hBranch.congr_of_eventuallyEq ?_
      filter_upwards with y
      simp [rho, exercise1410SecondBranch, sub_eq_add_neg, add_assoc, add_comm]
  -- Transfer the coordinate derivative back through the Euclidean-space equivalence.
  exact (iso.comp_hasFDerivAt_iff (f := exercise1410SmoothMap eps) (x := x) (f' := D)).mp <| by
    simpa [exercise1410SmoothMap, rho, iso, D] using hrho

/-- Helper for Chapter14 Exercise 14.10: the Fréchet derivative of the smooth map is the
Euclidean linear map induced by the explicit Jacobian matrix. -/
theorem exercise1410SmoothMap_fderiv_eq_jacobian (eps : ℝ) (x : Point) :
    fderiv ℝ (exercise1410SmoothMap eps) x =
      (Matrix.toEuclideanLin
        !![(1 : ℝ), -(2 * x 1); -1, 2 * (1 + eps) * x 1]).toContinuousLinearMap := by
  -- Read the derivative directly from the packaged `HasFDerivAt` witness.
  rw [(exercise1410SmoothMap_hasFDerivAtJacobian eps x).fderiv]

/-- For Exercise 14.10, the canonical Jacobian-transpose owner for
`exercise1410SmoothMap eps` is the explicit source matrix `A(x) = ∇ f(x)ᵀ`. -/
theorem exercise1410JacobianTranspose_eq
    (eps : ℝ) (x : Point) :
    compositeNonsmoothJacobianTranspose (exercise1410SmoothMap eps) x =
      !![(1 : ℝ), -1; -(2 * x 1), 2 * (1 + eps) * x 1] := by
  -- Route correction: identify the derivative matrix first and then use that the owner stores its
  -- transpose in the standard Euclidean bases.
  rw [compositeNonsmoothJacobianTranspose_eq, exercise1410SmoothMap_fderiv_eq_jacobian]
  -- The orthonormal-basis matrix of `Matrix.toEuclideanLin J` is exactly `J`, so only the
  -- transpose entries remain to check.
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.toEuclideanLin_eq_toLin_orthonormal]

/-- The Hessian of the first smooth branch in Exercise 14.10. -/
def exercise1410FirstComponentHessian : Matrix (Fin 2) (Fin 2) ℝ :=
  !![(0 : ℝ), 0; 0, -2]

/-- The Hessian of the second smooth branch in Exercise 14.10. -/
def exercise1410SecondComponentHessian (eps : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![(0 : ℝ), 0; 0, 2 * (1 + eps)]

/-- The source matrix `B_k = λ₀ ∇²f₁(x_k) + λ₁ ∇²f₂(x_k)` from `(14.7.7)` specialized to
Exercise 14.10. -/
def exercise1410HessianApproximation (eps : ℝ) (weights : Point) : Matrix (Fin 2) (Fin 2) ℝ :=
  weights 0 • exercise1410FirstComponentHessian +
    weights 1 • exercise1410SecondComponentHessian eps

/-- The source starting point is `(delta, delta^2)`. -/
def exercise1410InitialPoint (delta : ℝ) : Point :=
  !₂[delta, delta ^ (2 : ℕ)]

/-- The source initial trust-region radius is `0.5 * delta`. -/
def exercise1410InitialRadius (delta : ℝ) : ℝ :=
  (1 / 2 : ℝ) * delta

/-- The canonical Chapter 13 `ℓ∞` norm owner on the coordinate realization `d.ofLp`
specializes in `ℝ²` to `max {|d₁|, |d₂|}`. -/
theorem exercise1410LinftyNorm_eq (d : Point) :
    ‖d.ofLp‖∞ = max ‖d 0‖ ‖d 1‖ := by
  -- The `Fin 2` supremum contains exactly the two coordinate absolute values.
  simpa [Finset.univ_fin2, Finset.sup'_insert, Finset.sup'_singleton, Real.norm_eq_abs] using
    (linftyNorm_eq_finset_sup'_abs d.ofLp)

/-- Helper for Chapter14 Exercise 14.10: in `ℝ²`, the Euclidean norm is bounded by the sum of the
absolute values of the two coordinates. -/
theorem exercise1410Norm_le_sumAbsCoords (d : Point) :
    ‖d‖ ≤ ‖d 0‖ + ‖d 1‖ := by
  -- Compare the squared Euclidean norm with the square of the coordinatewise `ℓ₁` bound.
  have hsq : ‖d‖ ^ 2 ≤ (‖d 0‖ + ‖d 1‖) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simpa [Fin.sum_univ_two, sq_abs, pow_two, add_comm, add_left_comm, add_assoc,
      mul_add, add_mul, mul_comm, mul_left_comm, mul_assoc] using
      (Finset.sum_sq_le_sq_sum_of_nonneg
        (s := Finset.univ) (f := fun i : Fin 2 ↦ |d i|)
        (fun i _ ↦ abs_nonneg (d i)))
  -- The right-hand side is nonnegative, so the squared comparison descends to the norms.
  exact le_of_sq_le_sq hsq (by positivity)

/-- Helper for Chapter14 Exercise 14.10: in `ℝ²`, the Euclidean norm is bounded by twice the
coordinatewise maximum. -/
theorem exercise1410Norm_le_two_mulLinfty (d : Point) :
    ‖d‖ ≤ 2 * max ‖d 0‖ ‖d 1‖ := by
  -- First bound the Euclidean norm by the coordinatewise `ℓ₁` norm, then dominate each
  -- coordinate by the `ℓ∞` maximum.
  calc
    ‖d‖ ≤ ‖d 0‖ + ‖d 1‖ := exercise1410Norm_le_sumAbsCoords d
    _ ≤ 2 * max ‖d 0‖ ‖d 1‖ := by
      nlinarith [le_max_left ‖d 0‖ ‖d 1‖, le_max_right ‖d 0‖ ‖d 1‖]

/-- Helper for Chapter14 Exercise 14.10: the source initial point `(delta, delta^2)` is nonzero
whenever `delta > 0`. -/
theorem exercise1410InitialPoint_ne_zero {delta : ℝ} (hδ : 0 < delta) :
    exercise1410InitialPoint delta ≠ (0 : Point) := by
  -- The first coordinate already equals `delta`, so positivity rules out the zero vector.
  intro hzero
  have hcoord :
      exercise1410InitialPoint delta 0 = (0 : Point) 0 := congrArg (fun x : Point ↦ x 0) hzero
  exact hδ.ne' (by simpa [exercise1410InitialPoint] using hcoord)

/-- Helper for Chapter14 Exercise 14.10: for the specialized `ℓ∞` trust region in `ℝ²`,
feasibility is equivalent to the coordinatewise box bounds `-Δ ≤ d_j ≤ Δ`. -/
theorem exercise1410Feasible_mem_iff_coordwise
    (Δ : ℝ) (d : Point) :
    d ∈ trustRegionPenaltyFeasibleSet linftyNorm Δ ↔
      ∀ j : Fin 2, -Δ ≤ d j ∧ d j ≤ Δ := by
  -- Rewrite the `ℓ∞` constraint as a two-coordinate supremum bound and compare each coordinate
  -- separately.
  rw [mem_trustRegionPenaltyFeasibleSet_iff, satisfiesTrustRegionConstraint_iff,
    linftyNorm_eq_finset_sup'_abs]
  constructor
  · intro h j
    have hj : j ∈ Finset.univ := by
      simp
    exact abs_le.mp
      ((Finset.le_sup' (s := Finset.univ) (f := fun i : Fin 2 ↦ |d i|) hj).trans h)
  · intro h
    refine Finset.sup'_le (s := Finset.univ) (f := fun i : Fin 2 ↦ |d i|) Finset.univ_nonempty ?_
    intro j hj
    exact abs_le.mpr (h j)

/-- Helper for Chapter14 Exercise 14.10: the `ℓ∞` trust-region feasible set is compact because
it is closed and bounded in the finite-dimensional Euclidean metric. -/
theorem exercise1410SubproblemFeasibleSet_isCompact (Δk : ℝ) :
    IsCompact (trustRegionPenaltyFeasibleSet linftyNorm Δk : Set Point) := by
  by_cases hΔk : Δk < 0
  · -- A negative radius makes the coordinate box inconsistent, so the feasible set is empty.
    have hempty :
        (trustRegionPenaltyFeasibleSet linftyNorm Δk : Set Point) = ∅ := by
      ext d
      constructor
      · intro hd
        have hbox := (exercise1410Feasible_mem_iff_coordwise Δk d).1 hd 0
        simp at hbox
        linarith
      · simp
    simp [hempty]
  · have hClosed :
        IsClosed (trustRegionPenaltyFeasibleSet linftyNorm Δk : Set Point) := by
        have hEq :
            (trustRegionPenaltyFeasibleSet linftyNorm Δk : Set Point) =
              {d : Point | -Δk ≤ d.ofLp 0 ∧ d.ofLp 0 ≤ Δk} ∩
                {d : Point | -Δk ≤ d.ofLp 1 ∧ d.ofLp 1 ≤ Δk} := by
          ext d
          simp [exercise1410Feasible_mem_iff_coordwise]
        have hcoord0 :
            IsClosed ({d : Point | -Δk ≤ d.ofLp 0 ∧ d.ofLp 0 ≤ Δk} : Set Point) := by
          -- Each coordinate box is the intersection of two closed halfspaces.
          simpa [Set.preimage, Set.setOf_and] using
            ((isClosed_Ici.preimage
                (PiLp.continuous_apply (p := (2 : ENNReal)) (β := fun _ : Fin 2 ↦ ℝ)
                  (0 : Fin 2))).inter
              (isClosed_Iic.preimage
                (PiLp.continuous_apply (p := (2 : ENNReal)) (β := fun _ : Fin 2 ↦ ℝ)
                  (0 : Fin 2))))
        have hcoord1 :
            IsClosed ({d : Point | -Δk ≤ d.ofLp 1 ∧ d.ofLp 1 ≤ Δk} : Set Point) := by
          -- The same closed-halfspace argument applies to the second coordinate.
          simpa [Set.preimage, Set.setOf_and] using
            ((isClosed_Ici.preimage
                (PiLp.continuous_apply (p := (2 : ENNReal)) (β := fun _ : Fin 2 ↦ ℝ)
                  (1 : Fin 2))).inter
              (isClosed_Iic.preimage
                (PiLp.continuous_apply (p := (2 : ENNReal)) (β := fun _ : Fin 2 ↦ ℝ)
                  (1 : Fin 2))))
        simpa [hEq] using hcoord0.inter hcoord1
    have hBounded :
        Bornology.IsBounded (trustRegionPenaltyFeasibleSet linftyNorm Δk : Set Point) := by
      have hΔk_nonneg : 0 ≤ Δk := le_of_not_gt hΔk
      rw [Metric.isBounded_iff_subset_closedBall (0 : Point)]
      refine ⟨2 * Δk, ?_⟩
      intro d hd
      rw [Metric.mem_closedBall, dist_zero_right]
      calc
        ‖d‖ ≤ 2 * max ‖d 0‖ ‖d 1‖ := exercise1410Norm_le_two_mulLinfty d
        _ ≤ 2 * Δk := by
          have hbox := (exercise1410Feasible_mem_iff_coordwise Δk d).1 hd
          have h0 := hbox 0
          have h1 := hbox 1
          have hnorm0 : ‖d 0‖ ≤ Δk := by
            simpa [Real.norm_eq_abs] using (abs_le.mpr h0)
          have hnorm1 : ‖d 1‖ ≤ Δk := by
            simpa [Real.norm_eq_abs] using (abs_le.mpr h1)
          gcongr
          exact max_le hnorm0 hnorm1
    -- In Euclidean space, closed and bounded sets are compact.
    exact Metric.isCompact_of_isClosed_isBounded hClosed hBounded

/-- Helper for Chapter14 Exercise 14.10: the specialized trust-region model is continuous in the
step variable. -/
theorem exercise1410Model_continuous
    (eps : ℝ) (xk : Point) (Bk : Matrix (Fin 2) (Fin 2) ℝ) :
    Continuous (compositeNonsmoothTrustRegionModel (exercise1410Problem eps) xk Bk) := by
  -- Route correction: continuity is easier through the owner formula than through an explicit
  -- Jacobian matrix computation. Every ingredient is continuous in the step variable.
  let A := compositeNonsmoothJacobianTranspose (exercise1410SmoothMap eps) xk
  change Continuous
    (fun d : Point ↦
      exercise1410OuterMax
        (exercise1410SmoothMap eps xk + WithLp.toLp 2 (A.transpose.mulVec d.ofLp)) +
        (1 / 2 : ℝ) * dotProduct d.ofLp (Bk.mulVec d.ofLp))
  have hOuter : Continuous exercise1410OuterMax := by
    -- The outer function is the maximum of the two coordinate projections.
    change Continuous (fun y : Point ↦ max (y.ofLp 0) (y.ofLp 1))
    simpa using
      (PiLp.continuous_apply (p := (2 : ENNReal)) (β := fun _ : Fin 2 ↦ ℝ) (0 : Fin 2)).max
        (PiLp.continuous_apply (p := (2 : ENNReal)) (β := fun _ : Fin 2 ↦ ℝ) (1 : Fin 2))
  have hJacobianStep :
      Continuous (fun d : Point ↦ WithLp.toLp 2 (A.transpose.mulVec d.ofLp)) := by
    -- The Jacobian term is a fixed matrix action followed by the canonical `toLp` transport.
    have hmul :
        Continuous (fun d : Point ↦ A.transpose.mulVec d.ofLp) := by
      exact Continuous.matrix_mulVec continuous_const
        (PiLp.continuous_ofLp (p := (2 : ENNReal)) (β := fun _ : Fin 2 ↦ ℝ))
    exact (PiLp.continuous_toLp (p := (2 : ENNReal)) (β := fun _ : Fin 2 ↦ ℝ)).comp hmul
  have hAffine :
      Continuous
        (fun d : Point ↦
          exercise1410SmoothMap eps xk + WithLp.toLp 2 (A.transpose.mulVec d.ofLp)) := by
    -- Adding the constant smooth-map value preserves continuity.
    exact continuous_const.add hJacobianStep
  have hQuadratic :
      Continuous (fun d : Point ↦ (1 / 2 : ℝ) * dotProduct d.ofLp (Bk.mulVec d.ofLp)) := by
    -- The quadratic term is a constant multiple of a continuous dot product.
    have hmul :
        Continuous (fun d : Point ↦ Bk.mulVec d.ofLp) := by
      exact Continuous.matrix_mulVec continuous_const
        (PiLp.continuous_ofLp (p := (2 : ENNReal)) (β := fun _ : Fin 2 ↦ ℝ))
    exact continuous_const.mul
      ((PiLp.continuous_ofLp (p := (2 : ENNReal)) (β := fun _ : Fin 2 ↦ ℝ)).dotProduct hmul)
  exact (hOuter.comp hAffine).add hQuadratic

/-- Helper for Chapter14 Exercise 14.10: every `ℓ∞` trust-region subproblem for the specialized
problem admits a global minimizer. -/
theorem exercise1410SubproblemSolution_exists
    (eps : ℝ) (xk : Point) (Bk : Matrix (Fin 2) (Fin 2) ℝ) (Δk : ℝ) (hΔk : 0 ≤ Δk) :
    ∃ dk : Point,
      IsCompositeNonsmoothTrustRegionSolution linftyNorm (exercise1410Problem eps) xk Bk Δk dk := by
  -- Compactness of the feasible box and continuity of the model yield a global minimizer.
  let feasibleSet : Set Point := trustRegionPenaltyFeasibleSet linftyNorm Δk
  have hcompact : IsCompact feasibleSet := by
    simpa [feasibleSet] using exercise1410SubproblemFeasibleSet_isCompact Δk
  have hnonempty : feasibleSet.Nonempty := by
    refine ⟨0, ?_⟩
    change (0 : Point) ∈ trustRegionPenaltyFeasibleSet linftyNorm Δk
    rw [mem_trustRegionPenaltyFeasibleSet_iff, satisfiesTrustRegionConstraint_iff]
    simpa [linftyNorm, lpNorm] using hΔk
  obtain ⟨dk, hdk_mem, hdk_min⟩ :=
    hcompact.exists_isMinOn hnonempty (exercise1410Model_continuous eps xk Bk).continuousOn
  exact ⟨dk, ⟨by simpa [feasibleSet] using hdk_mem, by simpa [feasibleSet] using hdk_min⟩⟩

/-- Helper for Chapter14 Exercise 14.10: the dyadic geometric sequence
`k ↦ ((1 / 2 : ℝ) ^ k) • v` has root-error sequence converging to `1 / 2` whenever `v ≠ 0`. -/
theorem geometricHalfRootSequence_tendsto
    (v : Point) (hv : v ≠ 0) :
    Tendsto
      (fun k : ℕ ↦
        Real.rpow (‖(((1 / 2 : ℝ) ^ k) • v : Point)‖) (1 / (k + 1 : ℝ)))
      atTop
      (nhds (1 / 2 : ℝ)) := by
  -- The constant base `2 * ‖v‖` is positive, so `t ↦ (2 * ‖v‖)^t` is continuous at `0`.
  have hvnorm_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hbase_ne : (2 * ‖v‖ : ℝ) ≠ 0 := by
    nlinarith
  have hpow_tendsto :
      Tendsto
        (fun k : ℕ ↦ Real.rpow (2 * ‖v‖) (1 / (k + 1 : ℝ)))
        atTop
        (nhds (1 : ℝ)) := by
    have hconst_tendsto :
        Tendsto (fun t : ℝ ↦ Real.rpow (2 * ‖v‖) t) (nhds 0) (nhds (1 : ℝ)) := by
      exact (Real.continuous_const_rpow hbase_ne).tendsto' 0 1 (Real.rpow_zero _)
    convert hconst_tendsto.comp tendsto_one_div_add_atTop_nhds_zero_nat using 1
    ext k
    simp [one_div]
  have hrewrite :
      (fun k : ℕ ↦
        Real.rpow (‖(((1 / 2 : ℝ) ^ k) • v : Point)‖) (1 / (k + 1 : ℝ))) =
        fun k : ℕ ↦ (1 / 2 : ℝ) * Real.rpow (2 * ‖v‖) (1 / (k + 1 : ℝ)) := by
    funext k
    have hpow_nonneg : 0 ≤ ((1 / 2 : ℝ) ^ k) := by
      positivity
    have hnorm_eq :
        ‖(((1 / 2 : ℝ) ^ k) • v : Point)‖ = ((1 / 2 : ℝ) ^ k) * ‖v‖ := by
      rw [norm_smul, Real.norm_of_nonneg hpow_nonneg]
    have hsplit :
        ((1 / 2 : ℝ) ^ k) * ‖v‖ = ((1 / 2 : ℝ) ^ (k + 1 : ℕ)) * (2 * ‖v‖) := by
      calc
        ((1 / 2 : ℝ) ^ k) * ‖v‖ = (((1 / 2 : ℝ) ^ k) * (1 / 2)) * (2 * ‖v‖) := by
          ring
        _ = ((1 / 2 : ℝ) ^ (k + 1 : ℕ)) * (2 * ‖v‖) := by
          rw [← pow_succ]
    rw [hnorm_eq, hsplit]
    have hmul :
        Real.rpow
            (((1 / 2 : ℝ) ^ (k + 1 : ℕ)) * (2 * ‖v‖))
            (1 / (k + 1 : ℝ)) =
          Real.rpow (((1 / 2 : ℝ) ^ (k + 1 : ℕ)) : ℝ) (1 / (k + 1 : ℝ)) *
            Real.rpow (2 * ‖v‖) (1 / (k + 1 : ℝ)) := by
      exact Real.mul_rpow
        (x := ((1 / 2 : ℝ) ^ (k + 1 : ℕ)))
        (y := 2 * ‖v‖)
        (z := 1 / (k + 1 : ℝ))
        (by positivity)
        (by positivity)
    rw [hmul]
    have hcancel : (((k + 1 : ℕ) : ℝ) * (1 / (k + 1 : ℝ))) = 1 := by
      have hk1_pos : 0 < (k : ℝ) + 1 := by
        positivity
      have hk1_ne : (k : ℝ) + 1 ≠ 0 := hk1_pos.ne'
      calc
        (((k + 1 : ℕ) : ℝ) * (1 / (k + 1 : ℝ))) = ((k : ℝ) + 1) * (((k : ℝ) + 1)⁻¹) := by
          norm_num [one_div]
        _ = 1 := by
          rw [mul_inv_cancel₀ hk1_ne]
    rw [show
      Real.rpow (((1 / 2 : ℝ) ^ (k + 1 : ℕ)) : ℝ) (1 / (k + 1 : ℝ)) =
        (1 / 2 : ℝ) ^ ((((k + 1 : ℕ) : ℝ) * (1 / (k + 1 : ℝ)))) by
          simpa using
            (Real.rpow_natCast_mul
              (x := (1 / 2 : ℝ))
              (by positivity : 0 ≤ (1 / 2 : ℝ))
              (n := k + 1)
              (z := 1 / (k + 1 : ℝ))).symm]
    rw [hcancel, Real.rpow_one]
  -- After normalizing the root term, the limit is a constant multiple of a continuous `rpow`.
  rw [hrewrite]
  simpa [one_mul] using (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ (1 / 2 : ℝ)) atTop
    (nhds (1 / 2 : ℝ))).mul hpow_tendsto

/-- Helper for Chapter14 Exercise 14.10: the first `R`-rate of a nonzero dyadic geometric
sequence is exactly `1 / 2`. -/
theorem rRate_one_geometricHalfSmul_eq_half
    (v : Point) (hv : v ≠ 0) :
    R[1] (fun k : ℕ ↦ ((1 / 2 : ℝ) ^ k) • v) (0 : Point) = (1 / 2 : ℝ) := by
  -- Rewrite `R[1]` as the limsup of the root-error sequence and identify that sequence's limit.
  rw [rRate_eq_limsup]
  have hroot_tendsto :
      Tendsto
        (fun k : ℕ ↦
          Real.rpow
            (‖(((1 / 2 : ℝ) ^ k) • v : Point) - (0 : Point)‖)
            (rRateExponent 1 k))
        atTop
        (nhds (1 / 2 : ℝ)) := by
    simpa [rRateExponent_eq, one_div] using geometricHalfRootSequence_tendsto v hv
  simpa using hroot_tendsto.limsup_eq

/-- Helper for Chapter14 Exercise 14.10: the explicit geometric sequence on the source initial
point converges linearly, but not superlinearly, to the origin. -/
theorem exercise1410InitialPoint_geometric_linear_not_superlinear
    (delta : ℝ) (hδ : 0 < delta) :
    rLinearConvergenceTo
        (fun k : ℕ ↦ ((1 / 2 : ℝ) ^ k) • exercise1410InitialPoint delta)
        (0 : Point) ∧
      ¬ rSuperlinearConvergenceTo
        (fun k : ℕ ↦ ((1 / 2 : ℝ) ^ k) • exercise1410InitialPoint delta)
        (0 : Point) := by
  -- The geometric dyadic factor drives the iterate norm to `0`, hence the iterate sequence
  -- tends to the origin.
  have hTendsto :
      Tendsto
        (fun k : ℕ ↦ ((1 / 2 : ℝ) ^ k) • exercise1410InitialPoint delta)
        atTop
        (nhds (0 : Point)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simpa [norm_smul, mul_comm] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one
        (show 0 ≤ (1 / 2 : ℝ) by norm_num)
        (show (1 / 2 : ℝ) < 1 by norm_num)).mul_const ‖exercise1410InitialPoint delta‖
  -- The exact first `R`-rate is `1 / 2`, so the convergence is linear but not superlinear.
  have hRate :
      R[1]
        (fun k : ℕ ↦ ((1 / 2 : ℝ) ^ k) • exercise1410InitialPoint delta)
        (0 : Point) = (1 / 2 : ℝ) :=
    rRate_one_geometricHalfSmul_eq_half
      (exercise1410InitialPoint delta)
      (exercise1410InitialPoint_ne_zero hδ)
  constructor
  · rw [rLinearConvergenceTo_iff]
    refine ⟨hTendsto, ?_, ?_⟩ <;> linarith [hRate]
  · intro hSuper
    rw [rSuperlinearConvergenceTo_iff] at hSuper
    linarith [hRate, hSuper.2]

local notation "Method" => CompositeNonsmoothTrustRegionMethod 2 2 linftyNorm

/-- An `Exercise1410Run eps delta` is a Chapter 14.7 `ℓ∞` trust-region run specialized to the
Exercise 14.10 objective with source starting point `(delta, delta^2)` and source initial
trust-region radius `0.5 * delta`. The remaining algorithmic choices, such as the multiplier
sequence and exact stagewise subproblem solutions, stay inside the chosen run. -/
structure Exercise1410Run (eps delta : ℝ) where
  toMethod : Method
  problem_eq : toMethod.problem = exercise1410Problem eps
  initialPoint_eq : toMethod.initialPoint = exercise1410InitialPoint delta
  initialRadius_eq : toMethod.initialRadius = exercise1410InitialRadius delta
