/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter05.Theorem_5_2_1
import SunYuanOptimizationTheoryMethods.Chapter05.Assumption_5_3_1
import SunYuanOptimizationTheoryMethods.Chapter05.Algorithm_5_1_1
import Mathlib.Analysis.Calculus.ContDiff.Basic
import SunYuanOptimizationTheoryMethods.Chapter05.Definition_5_2_extra_1

noncomputable section

open Matrix
open GeneralQuasiNewtonMethod

variable {n : ℕ}

local notation "Point" => EuclideanSpace ℝ (Fin n)
local notation "MatrixN" => Matrix (Fin n) (Fin n) ℝ

private theorem innerEuclidean_eq_dot (s y : Point) :
    inner ℝ s y = dotProduct s y := by
  rw [real_inner_comm]
  simpa using EuclideanSpace.inner_eq_star_dotProduct y s

namespace GeneralQuasiNewtonMethod

section BroydenClassRun

variable {f : (EuclideanSpace ℝ (Fin n)) → ℝ}

namespace IsBroydenClassRun

/-- Every Broyden-class run records an exact line-search step at each stage. -/
theorem exactLineSearch
    {A : GeneralQuasiNewtonMethod f} {φ : ℕ → ℝ} (hBroyden : IsBroydenClassRun A φ) (k : ℕ) :
    IsExactLineSearchStepOnNonnegativeRay f (A k) (A.d k) (A.α k) :=
  -- Read the stagewise exact line search directly from the owner-level run bundle.
  hBroyden.toHasExactLineSearchOnNonnegativeRay.exactLineSearch k

/-- Every nonterminal Broyden-class stage has a nonzero secant denominator in inner-product
form. -/
theorem secant_inner_ne_zero
    {A : GeneralQuasiNewtonMethod f} {φ : ℕ → ℝ}
    (hBroyden : IsBroydenClassRun A φ) (k : ℕ) (hk : A.ε < ‖A.g k‖) :
    inner ℝ (broydenStep (E := Point) A k) (broydenSecant (E := Point) A.g k) ≠ 0 :=
  by
  -- Convert the canonical `dotProduct` denominator back to the inner-product spelling used below.
  simpa [dotProduct, innerEuclidean_eq_dot] using! hBroyden.secant_dot_ne_zero k hk

/-- Every nonterminal Broyden-class stage has a nonzero curvature denominator in inner-product
form. -/
theorem curvature_inner_ne_zero
    {A : GeneralQuasiNewtonMethod f} {φ : ℕ → ℝ}
    (hBroyden : IsBroydenClassRun A φ) (k : ℕ) (hk : A.ε < ‖A.g k‖) :
    inner ℝ (broydenSecant (E := Point) A.g k) ((A.matrix k).toEuclideanLin (broydenSecant (E := Point) A.g k)) ≠ 0 :=
  by
  -- Convert the canonical matrix-vector curvature denominator to the inner-product spelling.
  simpa only [ innerEuclidean_eq_dot] using! hBroyden.curvature_dot_ne_zero k hk

/-- Every nonterminal Broyden-class stage minimizes the line-search objective on the
nonnegative ray. -/
theorem isMinOn
    {A : GeneralQuasiNewtonMethod f} {φ : ℕ → ℝ}
    (hBroyden : IsBroydenClassRun A φ) (k : ℕ) :
    IsMinOn (LineSearch.profile f (A k) (A.d k)) (Set.Ici 0) (A.α k) :=
  -- Read the stagewise exact line search directly and project its minimizer field.
  (hBroyden.exactLineSearch k).isMinOn

/-- Every nonterminal Broyden-class stage has exact line search, admissible secant denominators,
and the explicit inverse-Hessian Broyden update formula. -/
theorem innerStepSpec
    {A : GeneralQuasiNewtonMethod f} {φ : ℕ → ℝ}
    (hBroyden : IsBroydenClassRun A φ) {k : ℕ}
    (hk : A.ε < ‖A.g k‖) :
    IsMinOn (LineSearch.profile f (A k) (A.d k)) (Set.Ici 0) (A.α k) ∧
      inner ℝ (broydenStep (E := Point) A k) (broydenSecant (E := Point) A.g k) ≠ 0 ∧
      inner ℝ (broydenSecant (E := Point) A.g k) ((A.matrix k).toEuclideanLin (broydenSecant (E := Point) A.g k)) ≠ 0 ∧
      A.matrix (k + 1) =
        broydenClassInverseUpdate
          (A.matrix k) (broydenStep (E := Point) A k) (broydenSecant (E := Point) A.g k) (φ k) :=
  -- Package the exact-line-search owner and both denominator facts with the update formula once.
  ⟨hBroyden.isMinOn k, hBroyden.secant_inner_ne_zero k hk,
    hBroyden.curvature_inner_ne_zero k hk, hBroyden.update_eq k hk⟩

end IsBroydenClassRun

end BroydenClassRun

end GeneralQuasiNewtonMethod

/-- The Chapter 5 auxiliary BFGS matrix `Hₖ₊₁ᴮᶠᴳˢ`, obtained by applying one inverse-BFGS update
to the current Broyden matrix `A.matrix k`. -/
abbrev broydenClassBfgsMatrix
    {f : Point → ℝ} (A : GeneralQuasiNewtonMethod f) (k : ℕ) :
    Matrix (Fin n) (Fin n) ℝ :=
  bfgsInverseUpdate (A.matrix k) (broydenStep (E := Point) A k) (broydenSecant (E := Point) A.g k)

/-- Expanding `broydenClassBfgsMatrix A k` recovers the source auxiliary BFGS update built from
the stage-`k` Broyden matrix. -/
theorem broydenClassBfgsMatrix_eq
    {f : Point → ℝ} (A : GeneralQuasiNewtonMethod f) (k : ℕ) :
    broydenClassBfgsMatrix A k =
      bfgsInverseUpdate (A.matrix k) (broydenStep (E := Point) A k) (broydenSecant (E := Point) A.g k) :=
  rfl

/-- The canonical matrix controlling the stage-`k` exact line search in Theorem 5.2.4: at stage
`0` it is the common initial matrix `H₀`, and at stage `k + 1` it is the auxiliary BFGS update
built from the preceding Broyden matrix. -/
abbrev broydenClassControlMatrix
    {f : Point → ℝ} (A : GeneralQuasiNewtonMethod f) : ℕ →
    Matrix (Fin n) (Fin n) ℝ
  | 0 => A.matrix 0
  | k + 1 => broydenClassBfgsMatrix A k

/-- At stage `0`, the control matrix from Theorem 5.2.4 is the common initial inverse matrix
`H₀`. -/
@[simp] theorem broydenClassControlMatrix_zero
    {f : Point → ℝ} (A : GeneralQuasiNewtonMethod f) :
    broydenClassControlMatrix A 0 = A.matrix 0 :=
  rfl

/-- At stage `k + 1`, the control matrix from Theorem 5.2.4 is the preceding auxiliary BFGS
matrix. -/
@[simp] theorem broydenClassControlMatrix_succ
    {f : Point → ℝ}
    (A : GeneralQuasiNewtonMethod f) (k : ℕ) :
    broydenClassControlMatrix A (k + 1) = broydenClassBfgsMatrix A k :=
  rfl

/-- Helper for Chapter05 Theorem 5.2.4: a positive-definite matrix satisfies the weighted
Cauchy-Schwarz inequality on `EuclideanSpace ℝ (Fin n)`. -/
private theorem posDefMatrixCauchySchwarz (A : MatrixN) (hA : A.PosDef) (x y : Point) :
    |dotProduct x (A.mulVec y)| ≤
      Real.sqrt (dotProduct x (A.mulVec x)) * Real.sqrt (dotProduct y (A.mulVec y)) := by
  have hsymmBilin : A.toBilin'.IsSymm := by
    rw [Matrix.isSymm_toBilin'_iff_isSymm]
    simpa using hA.isHermitian
  have hsq := A.toBilin'.apply_sq_le_of_symm
      (fun z ↦ by
        simpa [Matrix.toBilin'_apply', Matrix.toQuadraticForm', Matrix.toLinearMap₂'_apply'] using
          hA.toQuadraticForm'.nonneg z)
      (show LinearMap.IsSymm A.toBilin' from ⟨hsymmBilin.eq⟩)
      x y
  have hxx : 0 ≤ dotProduct x (A.mulVec x) := by
    simpa [Matrix.toQuadraticForm', Matrix.toLinearMap₂'_apply'] using hA.toQuadraticForm'.nonneg x
  have hyy : 0 ≤ dotProduct y (A.mulVec y) := by
    simpa [Matrix.toQuadraticForm', Matrix.toLinearMap₂'_apply'] using hA.toQuadraticForm'.nonneg y
  have habs_sq :
      |dotProduct x (A.mulVec y)| ^ 2 ≤ dotProduct x (A.mulVec x) * dotProduct y (A.mulVec y) := by
    simpa [Matrix.toBilin'_apply', sq_abs] using hsq
  have hsqrt :
      (Real.sqrt (dotProduct x (A.mulVec x)) * Real.sqrt (dotProduct y (A.mulVec y))) ^ 2 =
        dotProduct x (A.mulVec x) * dotProduct y (A.mulVec y) := by
    calc
      (Real.sqrt (dotProduct x (A.mulVec x)) * Real.sqrt (dotProduct y (A.mulVec y))) ^ 2 =
          (Real.sqrt (dotProduct x (A.mulVec x))) ^ 2 *
            (Real.sqrt (dotProduct y (A.mulVec y))) ^ 2 := by
        ring
      _ = dotProduct x (A.mulVec x) * dotProduct y (A.mulVec y) := by
        rw [Real.sq_sqrt hxx, Real.sq_sqrt hyy]
  exact le_of_sq_le_sq (hsqrt.symm ▸ habs_sq) (by positivity)

/-- Helper for Chapter05 Theorem 5.2.4: a nonnegative scalar multiple of the Broyden correction
outer product is positive semidefinite. -/
private lemma local_broydenClassDirectionOuter_posSemidef
    (H : MatrixN) (s y : Point) (φ : ℝ) (hφ : 0 ≤ φ) :
    (φ •
        Matrix.vecMulVec
          (broydenClassDirection H s y).ofLp
          (broydenClassDirection H s y).ofLp).PosSemidef := by
  refine ⟨?_, ?_⟩
  · -- The Broyden correction is symmetric because it is a scaled self-outer product.
    simpa [isHermitian_iff_isSymm] using
      (outerSelf_isSymm (broydenClassDirection H s y)).smul φ
  · intro x
    let v := (broydenClassDirection H s y).ofLp
    have hQuadraticRewrite :
        x.sum (fun i xi ↦ x.sum fun j xj ↦
          xi * (φ * (v i * v j)) * xj) =
          x.sum (fun i xi ↦ x.sum fun j xj ↦ φ * (xi * (xj * (v i * v j)))) := by
      simp [mul_left_comm, mul_comm]
    have hExpand :
        x.sum (fun i xi ↦ x.sum fun j xj ↦ φ * (xi * (xj * (v i * v j)))) =
          φ * (x.sum fun i xi ↦ xi * v i) ^ (2 : ℕ) := by
      simp [pow_two, Finsupp.sum, Finset.mul_sum, mul_assoc, mul_left_comm, mul_comm]
    have hQuadratic :
        x.sum (fun i xi ↦ x.sum fun j xj ↦
          star xi * (φ • Matrix.vecMulVec v v) i j * xj) =
          φ * (x.sum fun i xi ↦ xi * v i) ^ (2 : ℕ) := by
      calc
        x.sum (fun i xi ↦ x.sum fun j xj ↦
            star xi * (φ • Matrix.vecMulVec v v) i j * xj)
            = x.sum (fun i xi ↦ x.sum fun j xj ↦
                xi * (φ * (v i * v j)) * xj) := by
                  simp only [star_trivial, Matrix.smul_apply, Matrix.vecMulVec_apply,
                    smul_eq_mul]
        _ = x.sum (fun i xi ↦ x.sum fun j xj ↦
              φ * (xi * (xj * (v i * v j)))) := hQuadraticRewrite
        _ = φ * (x.sum fun i xi ↦ xi * v i) ^ (2 : ℕ) := hExpand
    have hQuadNonneg :
        0 ≤ φ * (x.sum fun i xi ↦ xi * v i) ^ (2 : ℕ) :=
      mul_nonneg hφ (sq_nonneg _)
    -- The quadratic form reduces to `φ * (linear form)^2`, hence is nonnegative.
    exact hQuadratic ▸ hQuadNonneg

/-- Helper for Chapter05 Theorem 5.2.4: once `0 ≤ φ` and `0 < dotProduct s y`, the Broyden
inverse update stays positive definite. -/
private lemma local_broydenClassInverseUpdate_posDef_of_nonnegativeParameter
    (H : MatrixN) (hH : H.PosDef) (s y : Point) (φ : ℝ)
    (hφ : 0 ≤ φ) (hcurv : 0 < dotProduct s y) :
    (broydenClassInverseUpdate H s y φ).PosDef := by
  have hHsymm : Matrix.IsSymm H := by
    simpa [isHermitian_iff_isSymm] using hH.isHermitian
  have hsy : dotProduct s y ≠ 0 := ne_of_gt hcurv
  have hy : y ≠ 0 := right_ne_zero_of_dotProduct_ne_zero hsy
  have hyLp : y.ofLp ≠ 0 := by
    simpa using hy
  have hyHy : 0 < dotProduct y (H.mulVec y) := by
    -- Positive definiteness of `H` provides the second Broyden denominator.
    simpa using hH.dotProduct_mulVec_pos hyLp
  have hDfp :
      (dfpInverseUpdate H s y).PosDef :=
    dfpInverseUpdate_posDef_of_posDef_of_curvature_local H hH s y hcurv
  have hCorrection :
      (φ •
          Matrix.vecMulVec
            (broydenClassDirection H s y).ofLp
            (broydenClassDirection H s y).ofLp).PosSemidef :=
    local_broydenClassDirectionOuter_posSemidef H s y φ hφ
  -- Use the canonical `DFP + φ • v vᵀ` normal form and positivity of both summands.
  rw [broydenClassInverseUpdate_eq_dfpInverseUpdate_add H hHsymm s y φ hsy hyHy]
  simpa using hDfp.add_posSemidef hCorrection

/-!
The two runs in Theorem 5.2.4 may use any admissible schedules, including
different tails. The shared ray selector only fixes ties in the exact search.
The induction keeps the current iterate and the auxiliary BFGS update equal.
At the next stage the two positive scalings of the BFGS direction give the
same step. Both rank-one correction terms then cancel in the next BFGS update.
-/

namespace BroydenClassParameterIndependence

section

variable {f : EuclideanSpace ℝ (Fin n) → ℝ}

variable {I : Type} {params : I → ℕ → ℝ}
variable {run : I → GeneralQuasiNewtonMethod f}
variable {φ φ' : I}
variable {x0 : (EuclideanSpace ℝ (Fin n))}
variable {H0 : Matrix (Fin n) (Fin n) ℝ}
variable {select : ℕ → (EuclideanSpace ℝ (Fin n)) → (EuclideanSpace ℝ (Fin n)) → ℝ}

/-- Helper for Chapter05 Theorem 5.2.4: a generated prefix stays generated after restricting to an
earlier stage. -/
lemma generatedThrough_of_le {A : GeneralQuasiNewtonMethod f} {m k : ℕ}
    (hGenerated : A.GeneratedThrough k) (hmk : m ≤ k) :
    A.GeneratedThrough m := by
  -- Any stage strictly before `m` is also strictly before the longer generated prefix `k`.
  intro i hi
  exact hGenerated i (lt_of_lt_of_le hi hmk)

/-- Helper for Chapter05 Theorem 5.2.4: exact line search along the recorded direction can be
reparameterized as exact line search along the realized displacement `A (k + 1) - A k`, with
accepted step length `1`. -/
lemma exactLineSearch_onRealizedStep
    (A : GeneralQuasiNewtonMethod f)
    (hLineSearch :
      ∀ k : ℕ, IsExactLineSearchStepOnNonnegativeRay f (A k) (A.d k) (A.α k))
    (k : ℕ) :
    IsExactLineSearchStepOnNonnegativeRay f (A k) (A (k + 1) - A k) 1 := by
  by_cases hTerm : A.terminatedAt k
  · rw [isExactLineSearchStepOnNonnegativeRay_iff]
    constructor
    · norm_num
    intro α hα
    have hx : A (k + 1) = A k := A.x_eq_succ_of_terminatedAt hTerm
    -- On the frozen tail, the realized-step profile is constant.
    simp [hx, LineSearch.profile_apply]
  · have hNotStopped : A.ε < ‖A.g k‖ := lt_of_not_ge hTerm
    have hα_pos : 0 < A.α k := (A.stepSpec hNotStopped).2.1
    have hStep :
        A (k + 1) - A k = A.α k • A.d k := by
      have hUpdate : A (k + 1) = A k + A.α k • A.d k := (A.stepSpec hNotStopped).2.2.1
      -- Rewrite the realized displacement through the accepted update once.
      calc
        A (k + 1) - A k = (A k + A.α k • A.d k) - A k := by rw [hUpdate]
        _ = A.α k • A.d k := by abel
    rw [isExactLineSearchStepOnNonnegativeRay_iff]
    constructor
    · norm_num
    intro α hα
    have hOpt :
        LineSearch.profile f (A k) (A.d k) (A.α k) ≤
          LineSearch.profile f (A k) (A.d k) (A.α k * α) := by
      exact (isMinOn_iff.mp (hLineSearch k).isMinOn) _ (mul_nonneg hα_pos.le hα)
    -- Positive rescaling identifies the old minimizer `A.α k` with the unit step on the
    -- realized displacement profile.
    simpa [hStep, LineSearch.profile_apply, one_smul, smul_smul, mul_assoc, mul_left_comm,
      mul_comm] using hOpt

/-- Helper for Chapter05 Theorem 5.2.4: exact line search makes the next gradient orthogonal to
the realized displacement `A (k + 1) - A k`. -/
lemma exactLineSearch_stepOrthogonal
    (A : GeneralQuasiNewtonMethod f)
    (hLineSearch :
      ∀ k : ℕ, IsExactLineSearchStepOnNonnegativeRay f (A k) (A.d k) (A.α k))
    (k : ℕ) :
    dotProduct (A.g (k + 1)) (A (k + 1) - A k) = 0 := by
  have hDerivZero :
      deriv (LineSearch.profile f (A k) (A (k + 1) - A k)) 1 = 0 := by
    have hRealized :
        IsExactLineSearchStepOnNonnegativeRay f (A k) (A (k + 1) - A k) 1 :=
      exactLineSearch_onRealizedStep A hLineSearch k
    have hLocalMin :
        IsLocalMin (LineSearch.profile f (A k) (A (k + 1) - A k)) 1 :=
      hRealized.isMinOn.isLocalMin (Ici_mem_nhds (by norm_num : (0 : ℝ) < 1))
    -- The realized-step profile has a local minimum at the accepted unit step.
    exact hLocalMin.deriv_eq_zero
  have hGradAt :
      HasGradientAt f (A.g (k + 1)) (A k + (1 : ℝ) • (A (k + 1) - A k)) := by
    -- Rewrite the base point plus the realized displacement back to the next iterate.
    simpa [one_smul, sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using
      A.hasGradientAt (k + 1)
  have hDeriv :
      deriv (LineSearch.profile f (A k) (A (k + 1) - A k)) 1 =
        dotProduct (A.g (k + 1)) (A (k + 1) - A k) := by
    -- Differentiate the scalar profile using the recorded next gradient.
    simpa [PiLp.inner_apply, dotProduct, mul_comm] using
      hGradAt.deriv_lineSearchObjective_apply
  rw [hDeriv] at hDerivZero
  exact hDerivZero

/-- Helper for Chapter05 Theorem 5.2.4: exact line search makes the next gradient orthogonal to
the canonical realized step `broydenStep (E := Point) A k`. -/
lemma exactLineSearch_realizedStepOrthogonal
    (A : GeneralQuasiNewtonMethod f)
    (hLineSearch :
      ∀ k : ℕ, IsExactLineSearchStepOnNonnegativeRay f (A k) (A.d k) (A.α k))
    (k : ℕ) :
    dotProduct (A.g (k + 1)) (A (k + 1) - A k) = 0 := by
  -- This is the realized-displacement spelling used by the Chapter 5 step owner.
  exact exactLineSearch_stepOrthogonal A hLineSearch k

/-- Helper for Chapter05 Theorem 5.2.4: at every nonterminal stage, the realized Broyden step is
the accepted step size times the current inverse-matrix search direction. -/
lemma broydenStep_eq_negAlphaMatrixGradient
    (A : GeneralQuasiNewtonMethod f)
    {k : ℕ}
    (hk : A.ε < ‖A.g k‖) :
    broydenStep (E := Point) A k = -(A.α k) • Matrix.toEuclideanLin (A.matrix k) (A.g k) := by
  have hUpdate : A (k + 1) - A k = A.α k • A.d k := by
    -- Rewrite the realized displacement through the accepted quasi-Newton update once.
    rw [(A.stepSpec hk).2.2.1]
    abel
  have hDir : A.d k = -Matrix.toEuclideanLin (A.matrix k) (A.g k) :=
    A.direction_eq_matrix hk
  -- Normalize the realized step through the matrix-side direction owner.
  calc
    broydenStep (E := Point) A k = A.α k • A.d k := by simpa [broydenStep] using hUpdate
    _ = A.α k • (-Matrix.toEuclideanLin (A.matrix k) (A.g k)) := by rw [hDir]
    _ = -(A.α k) • Matrix.toEuclideanLin (A.matrix k) (A.g k) := by
          simp [smul_neg]

/-- Helper for Chapter05 Theorem 5.2.4: if two runs meet at the same iterate, then their
recorded gradients agree there as well. -/
lemma gradient_eq_of_iterate_eq
    {ψ ψ' : I} {k : ℕ}
    (hx : (run ψ).x k = (run ψ').x k) :
    (run ψ).g k = (run ψ').g k := by
  -- Move both recorded gradients to the canonical gradient owner at the common iterate.
  calc
    (run ψ).g k = gradient f ((run ψ).x k) := by
      symm
      simpa using (run ψ).gradient_eq k
    _ = gradient f ((run ψ').x k) := by rw [hx]
    _ = (run ψ').g k := by
      simpa using (run ψ').gradient_eq k

/-- Helper for Chapter05 Theorem 5.2.4: if two runs agree at consecutive iterates, then their
recorded secants agree at the earlier stage. -/
lemma secant_eq_of_consecutiveIterate_eq
    {ψ ψ' : I} {k : ℕ}
    (hxk : (run ψ).x k = (run ψ').x k)
    (hxkSucc : (run ψ).x (k + 1) = (run ψ').x (k + 1)) :
    broydenSecant (E := Point) (run ψ).g k = broydenSecant (run ψ').g k := by
  have hGradientk : (run ψ).g k = (run ψ').g k :=
    gradient_eq_of_iterate_eq hxk
  have hGradientSucc : (run ψ).g (k + 1) = (run ψ').g (k + 1) :=
    gradient_eq_of_iterate_eq hxkSucc
  -- Rewrite the secant once through the shared stage-`k` and stage-`k + 1` gradients.
  simp [broydenSecant, hGradientk, hGradientSucc]

/-- Helper for Chapter05 Theorem 5.2.4: along a generated Broyden-class prefix, every recorded
inverse matrix remains symmetric. -/
lemma matrix_isSymm_of_generated
    (hInitialMatrix : ∀ ψ : I, (run ψ).matrix 0 = H0)
    (hRun : ∀ ψ : I, IsBroydenClassRun (run ψ) (params ψ))
    (hMatrix0PosDef : H0.PosDef)
    {ψ : I} {k : ℕ}
    (hGenerated : (run ψ).GeneratedThrough k) :
    ((run ψ).matrix k).IsSymm := by
  induction k with
  | zero =>
      -- The common initial matrix is symmetric because it is positive definite.
      simpa [hInitialMatrix ψ, Matrix.isHermitian_iff_isSymm] using hMatrix0PosDef.isHermitian
  | succ j ih =>
      have hGeneratedPrev : (run ψ).GeneratedThrough j :=
        generatedThrough_of_le hGenerated (Nat.le_succ j)
      have hNotStopped : (run ψ).ε < ‖(run ψ).g j‖ := hGenerated j (Nat.lt_succ_self j)
      have hMatrixSymm : ((run ψ).matrix j).IsSymm := ih hGeneratedPrev
      -- Unfold the stage update once and use symmetry preservation of the Broyden update.
      simpa [GeneralQuasiNewtonMethod.IsBroydenClassRun.update_eq (hRun ψ) j hNotStopped] using
        (broydenClassInverseUpdate_isSymm
          hMatrixSymm
          (broydenStep (E := Point) (run ψ) j)
          (broydenSecant (run ψ).g j)
          (params ψ j))

/-- Helper for Chapter05 Theorem 5.2.4: at every generated nonterminal stage whose current matrix
is positive definite, the actual Broyden update is the auxiliary BFGS update plus the explicit
parameter-dependent rank-one correction. -/
lemma stageMatrix_eq_bfgsPlusCorrection
    (hInitialMatrix : ∀ ψ : I, (run ψ).matrix 0 = H0)
    (hRun : ∀ ψ : I, IsBroydenClassRun (run ψ) (params ψ))
    (hMatrix0PosDef : H0.PosDef)
    {ψ : I} {k : ℕ}
    (hGenerated : (run ψ).GeneratedThrough (k + 1))
    (hMatrixPosDef : ((run ψ).matrix k).PosDef) :
    (run ψ).matrix (k + 1) =
      broydenClassBfgsMatrix (run ψ) k
        + (params ψ k - 1) •
            Matrix.vecMulVec
              (broydenClassDirection
                ((run ψ).matrix k)
                (broydenStep (E := Point) (run ψ) k)
                (broydenSecant (E := Point) (run ψ).g k))
              (broydenClassDirection
                ((run ψ).matrix k)
                (broydenStep (E := Point) (run ψ) k)
                (broydenSecant (E := Point) (run ψ).g k)) := by
  have hGeneratedPrev : (run ψ).GeneratedThrough k :=
    generatedThrough_of_le hGenerated (Nat.le_succ k)
  have hNotStopped : (run ψ).ε < ‖(run ψ).g k‖ := hGenerated k (Nat.lt_succ_self k)
  have hMatrixSymm : ((run ψ).matrix k).IsSymm :=
    matrix_isSymm_of_generated hInitialMatrix hRun hMatrix0PosDef hGeneratedPrev
  have hsy :
      dotProduct (broydenStep (E := EuclideanSpace ℝ (Fin n)) (run ψ) k)
        (broydenSecant (E := EuclideanSpace ℝ (Fin n)) (run ψ).g k) ≠ 0 :=
    by
      simpa [dotProduct, innerEuclidean_eq_dot] using!
        GeneralQuasiNewtonMethod.IsBroydenClassRun.secant_inner_ne_zero (hRun ψ) k hNotStopped
  have hyHy :
      0 < dotProduct
        (broydenSecant (E := EuclideanSpace ℝ (Fin n)) (run ψ).g k)
        (((run ψ).matrix k).mulVec
          (broydenSecant (E := EuclideanSpace ℝ (Fin n)) (run ψ).g k)) := by
    have hy :
        broydenSecant (E := EuclideanSpace ℝ (Fin n)) (run ψ).g k ≠ 0 :=
      right_ne_zero_of_dotProduct_ne_zero hsy
    have hyLp : (broydenSecant (E := EuclideanSpace ℝ (Fin n)) (run ψ).g k).ofLp ≠ 0 := by
      intro hZero
      apply hy
      exact WithLp.ofLp_injective (p := 2) hZero
    -- Positive definiteness supplies the second denominator with the correct sign.
    simpa using hMatrixPosDef.dotProduct_mulVec_pos hyLp
  -- Route correction: rewrite once through the imported `BFGS + rank-one correction` formula.
  rw [GeneralQuasiNewtonMethod.IsBroydenClassRun.update_eq (hRun ψ) k hNotStopped]
  simpa [broydenClassBfgsMatrix] using
    (broydenClassInverseUpdate_eq_bfgsInverseUpdate_add
      ((run ψ).matrix k)
      hMatrixSymm
      (broydenStep (E := Point) (run ψ) k)
      (broydenSecant (E := Point) (run ψ).g k)
      (params ψ k)
      hsy
      hyHy)

/-- Helper for Chapter05 Theorem 5.2.4: the compact BFGS update ignores any rank-one seed
perturbation parallel to the current step, because the right BFGS projector annihilates that
step direction. -/
lemma bfgsInverseUpdate_eq_of_rankOneAlongStep
    (H : Matrix (Fin n) (Fin n) ℝ)
    (s y : Point)
    (a : ℝ)
    (hsy : dotProduct s y ≠ 0) :
    bfgsInverseUpdate (H + a • Matrix.vecMulVec s s) s y =
      bfgsInverseUpdate H s y := by
  let V : Matrix (Fin n) (Fin n) ℝ :=
    1 - (dotProduct s y)⁻¹ • Matrix.vecMulVec s y
  let W : Matrix (Fin n) (Fin n) ℝ :=
    1 - (dotProduct s y)⁻¹ • Matrix.vecMulVec y s
  have hStepProjector :
      Matrix.vecMulVec s s * W = 0 := by
    -- The right BFGS projector kills the current step `s`, so the whole rank-one term vanishes.
    have hVecMulStep : Matrix.vecMul s W = 0 := by
      ext j
      simp [W, Matrix.vecMul_sub, Matrix.vecMul_smul, Matrix.vecMul_vecMulVec, hsy]
    calc
      Matrix.vecMulVec s s * W = Matrix.vecMulVec s (Matrix.vecMul s W) := by
        rw [Matrix.vecMulVec_mul]
      _ = 0 := by
        rw [hVecMulStep]
        ext i j
        simp [Matrix.vecMulVec_apply]
  have hRankOneCore :
      V * (a • Matrix.vecMulVec s s) * W = 0 := by
    -- Once the right factor is zero, the left sandwich also vanishes.
    rw [Matrix.mul_assoc, Matrix.smul_mul, hStepProjector, smul_zero, Matrix.mul_zero]
  -- Expand the middle matrix once and discard the killed rank-one core.
  calc
    bfgsInverseUpdate (H + a • Matrix.vecMulVec s s) s y
        = V * H * W + V * (a • Matrix.vecMulVec s s) * W
            + (dotProduct s y)⁻¹ • Matrix.vecMulVec s s := by
              simp [bfgsInverseUpdate, V, W, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc,
                add_comm]
    _ = V * H * W + (dotProduct s y)⁻¹ • Matrix.vecMulVec s s := by
          rw [hRankOneCore]
          abel
    _ = bfgsInverseUpdate H s y := by
          rfl

/-- Helper for Chapter05 Theorem 5.2.4: for a positive-definite stage matrix, the source scalar
`μ = broydenClassMu H H⁻¹ s y` is at least `1`. This is the weighted Cauchy-Schwarz bridge
behind the degenerate-parameter lower bound. -/
lemma broydenClassMu_ge_one_of_posDef
    (H : Matrix (Fin n) (Fin n) ℝ)
    (hH : H.PosDef)
    (s y : Point)
    (hsy : dotProduct s y ≠ 0) :
    1 ≤ broydenClassMu H H⁻¹ s y := by
  -- Local instance justification (instance): the positive-definite stage matrix is invertible,
  -- and the inverse is needed only for the scalar `μ`.
  let _ : Invertible H := hH.isUnit.invertible
  have hInvPosDef : H⁻¹.PosDef := hH.inv
  have hsInvs_nonneg : 0 ≤ dotProduct s (H⁻¹.mulVec s) := by
    simpa [dotProduct] using hInvPosDef.posSemidef.dotProduct_mulVec_nonneg s
  have hyHy_nonneg : 0 ≤ dotProduct y (H.mulVec y) := by
    simpa [dotProduct] using hH.posSemidef.dotProduct_mulVec_nonneg y
  have hInvApply : Matrix.toEuclideanLin H (Matrix.toEuclideanLin H⁻¹ s) = s := by
    -- Collapse the inverse action back to the original step vector.
    simpa [Matrix.toLpLin_apply, Matrix.mulVec_mulVec, Matrix.mul_inv_of_invertible,
      Matrix.one_mulVec]
      using congrArg (fun M : Matrix (Fin n) (Fin n) ℝ ↦ M.mulVec s.ofLp)
        (Matrix.mul_inv_of_invertible (A := H))
  have hCauchy :
      |dotProduct y s| ≤
        Real.sqrt (dotProduct y (H.mulVec y)) *
          Real.sqrt (dotProduct s (H⁻¹.mulVec s)) := by
    -- Apply the weighted Cauchy-Schwarz inequality with the second vector `H⁻¹ s`.
    simpa [hInvApply, dotProduct_comm] using
      posDefMatrixCauchySchwarz H hH y (Matrix.toEuclideanLin H⁻¹ s)
  have hSq :
      (dotProduct s y) ^ (2 : ℕ) ≤
        dotProduct y (H.mulVec y) * dotProduct s (H⁻¹.mulVec s) := by
    have hSqAbs :
        |dotProduct y s| ^ (2 : ℕ) ≤
          (Real.sqrt (dotProduct y (H.mulVec y)) *
            Real.sqrt (dotProduct s (H⁻¹.mulVec s))) ^ (2 : ℕ) := by
      exact (sq_le_sq₀ (abs_nonneg _) (by positivity)).2 hCauchy
    have hRightSq :
        (Real.sqrt (dotProduct y (H.mulVec y)) *
          Real.sqrt (dotProduct s (H⁻¹.mulVec s))) ^ (2 : ℕ) =
          dotProduct y (H.mulVec y) * dotProduct s (H⁻¹.mulVec s) := by
      calc
        (Real.sqrt (dotProduct y (H.mulVec y)) *
            Real.sqrt (dotProduct s (H⁻¹.mulVec s))) ^ (2 : ℕ)
            = (Real.sqrt (dotProduct y (H.mulVec y))) ^ (2 : ℕ) *
                (Real.sqrt (dotProduct s (H⁻¹.mulVec s))) ^ (2 : ℕ) := by
                  ring
        _ = dotProduct y (H.mulVec y) * dotProduct s (H⁻¹.mulVec s) := by
              rw [Real.sq_sqrt hyHy_nonneg, Real.sq_sqrt hsInvs_nonneg]
    have hSqAbs' :
        (dotProduct s y) ^ (2 : ℕ) ≤
          (Real.sqrt (dotProduct y (H.mulVec y)) *
            Real.sqrt (dotProduct s (H⁻¹.mulVec s))) ^ (2 : ℕ) := by
      simpa [pow_two, sq_abs, dotProduct_comm] using hSqAbs
    have hSqMul :
        dotProduct s y * dotProduct s y ≤
          dotProduct y (H.mulVec y) * dotProduct s (H⁻¹.mulVec s) := by
      have hSqAbs'' :
          dotProduct s y * dotProduct s y ≤
            (Real.sqrt (dotProduct y (H.mulVec y)) *
              Real.sqrt (dotProduct s (H⁻¹.mulVec s))) ^ (2 : ℕ) := by
        simpa [pow_two] using hSqAbs'
      exact hRightSq.symm ▸ hSqAbs''
    simpa [pow_two] using hSqMul
  have hDenPos : 0 < (dotProduct s y) ^ (2 : ℕ) := by
    simpa [pow_two] using sq_pos_of_ne_zero hsy
  -- Divide the weighted Cauchy-Schwarz inequality by the positive denominator `(sᵀ y)^2`.
  exact
    (one_le_div₀ hDenPos).2 <| by
      simpa [broydenClassMu, pow_two, dotProduct_comm, mul_comm, mul_left_comm, mul_assoc]
        using hSq

/-- The lower bound from (5.2.20) is needed only when the curvature ratio
exceeds one. For μ = 1 there is no finite singular parameter. -/
def Admissible (A : GeneralQuasiNewtonMethod f) (p : ℕ → ℝ) : Prop :=
  ∀ j : ℕ, A.ε < ‖A.g j‖ → (A.matrix j).PosDef →
    let μ := broydenClassMu (A.matrix j) ((A.matrix j)⁻¹)
      (broydenStep (E := Point) A j) (broydenSecant A.g j)
    1 < μ → 1 / (1 - μ) < p j

/-- Positive diagonal coefficient in the Broyden update. -/
lemma parameterLower_gives_positiveCorrectionCoefficient
    (hRun : ∀ ψ : I, IsBroydenClassRun (run ψ) (params ψ))
    (hParameterLower : ∀ ψ, Admissible (run ψ) (params ψ))
    {ψ : I} {j : ℕ}
    (hNotStopped : (run ψ).ε < ‖(run ψ).g j‖)
    (hMatrixPosDef : ((run ψ).matrix j).PosDef) :
    0 <
      1 - params ψ j + params ψ j *
        broydenClassMu
          ((run ψ).matrix j) (((run ψ).matrix j)⁻¹)
          (broydenStep (E := Point) (run ψ) j) (broydenSecant (run ψ).g j) := by
  let μ :=
    broydenClassMu
      ((run ψ).matrix j) (((run ψ).matrix j)⁻¹)
      (broydenStep (E := Point) (run ψ) j) (broydenSecant (run ψ).g j)
  have hsy :
      dotProduct (broydenStep (E := EuclideanSpace ℝ (Fin n)) (run ψ) j)
        (broydenSecant (E := EuclideanSpace ℝ (Fin n)) (run ψ).g j) ≠ 0 :=
    by
      simpa [dotProduct, innerEuclidean_eq_dot] using!
        GeneralQuasiNewtonMethod.IsBroydenClassRun.secant_inner_ne_zero (hRun ψ) j hNotStopped
  have hμ_ge : 1 ≤ μ := by
    -- Positive definiteness of the current stage gives the weighted Cauchy-Schwarz bound `μ ≥ 1`.
    simpa [μ] using
      broydenClassMu_ge_one_of_posDef
        ((run ψ).matrix j) hMatrixPosDef
        (broydenStep (E := Point) (run ψ) j) (broydenSecant (run ψ).g j) hsy
  by_cases hDen : 1 - μ = 0
  · -- At the degenerate boundary `μ = 1`, the coefficient collapses to `1`.
    have hμ_eq : μ = 1 := by nlinarith
    change 0 < 1 - params ψ j + params ψ j * μ
    have hCoeff : 1 - params ψ j + params ψ j * μ = 1 := by
      rw [hμ_eq]
      ring
    rw [hCoeff]
    norm_num
  · have hDen_nonpos : 1 - μ ≤ 0 := by nlinarith
    have hDen_neg : 1 - μ < 0 := lt_of_le_of_ne hDen_nonpos (by simpa using hDen)
    have hLower : 1 / (1 - μ) < params ψ j :=
      hParameterLower ψ j hNotStopped hMatrixPosDef (show 1 < μ by linarith)
    have hMul : params ψ j * (1 - μ) < 1 := by
      -- Multiply the lower bound by the negative denominator once and normalize the sign.
      have hMul' : 1 > params ψ j * (1 - μ) := by
        exact (div_lt_iff_of_neg hDen_neg).mp hLower
      linarith
    -- Rewrite the target coefficient as `1 - params ψ j * (1 - μ)` and use the normalized inequality.
    nlinarith

/-- Helper for Chapter05 Theorem 5.2.4: positive definiteness of the stage-`j` matrix and exact
line search force the current secant curvature `sⱼᵀ yⱼ` to be strictly positive. -/
lemma stageCurvature_pos_of_generated
    (hRun : ∀ ψ : I, IsBroydenClassRun (run ψ) (params ψ))
    {ψ : I} {j : ℕ}
    (hGenerated : (run ψ).GeneratedThrough (j + 1))
    (hMatrixPosDef : ((run ψ).matrix j).PosDef) :
    0 < inner ℝ
          (broydenStep (fun i ↦ (run ψ).x i) j)
          (broydenSecant (fun i ↦ (run ψ).g i) j) := by
  let A := run ψ
  let H := A.matrix j
  let s := broydenStep (E := Point) A j
  let g := A.g j
  have hNotStopped : A.ε < ‖A.g j‖ := hGenerated j (Nat.lt_succ_self j)
  have hAlphaPos : 0 < A.α j := (A.stepSpec hNotStopped).2.1
  have hStep : s = -(A.α j) • H.toEuclideanLin g := by
    -- Rewrite the realized step through the canonical matrix-action direction formula.
    simpa [A, H, s, g] using broydenStep_eq_negAlphaMatrixGradient A hNotStopped
  have hgNormPos : 0 < ‖g‖ := by
    -- The generated prefix keeps stage `j` nonterminal, and Broyden runs record `ε = 0`.
    simpa [A, g, GeneralQuasiNewtonMethod.IsBroydenClassRun.epsilon_eq_zero (hRun ψ)] using
      hNotStopped
  have hgNe : g ≠ 0 := norm_ne_zero_iff.mp (ne_of_gt hgNormPos)
  have hgLp : g.ofLp ≠ 0 := by
    simpa using hgNe
  have hQuadPos : 0 < dotProduct g (H.mulVec g) := by
    -- Positive definiteness supplies the strict quadratic form on the current gradient.
    simpa [A, H, g] using hMatrixPosDef.dotProduct_mulVec_pos hgLp
  have hOrth :
      dotProduct (A.g (j + 1)) s = 0 := by
    -- Exact line search makes the next gradient orthogonal to the realized step.
    simpa [A, s, broydenStep] using
      exactLineSearch_stepOrthogonal A
        (GeneralQuasiNewtonMethod.IsBroydenClassRun.exactLineSearch (hRun ψ))
        j
  have hSecantExpand :
      dotProduct s (broydenSecant (fun i ↦ A.g i) j) = -dotProduct s g := by
    -- Normalize the secant once against the exact-line-search orthogonality.
    change dotProduct s (A.g (j + 1) - A.g j) = -dotProduct s g
    rw [dotProduct_sub]
    have hOrth' : dotProduct s (A.g (j + 1)) = 0 := by
      simpa [dotProduct_comm] using hOrth
    simp [g, hOrth']
  -- Route correction: compute `sⱼᵀ yⱼ` from `sⱼ = -αⱼ Hⱼ gⱼ` and the exact-line-search
  -- orthogonality, then appeal only to the stagewise positive definiteness already available.
  have hCurvature :
      dotProduct (broydenStep (E := Point) A j) (broydenSecant (fun i ↦ A.g i) j) =
        A.α j * dotProduct g (H.mulVec g) := by
    calc
      dotProduct (broydenStep (E := Point) A j) (broydenSecant (fun i ↦ A.g i) j)
          = -dotProduct s g := hSecantExpand
      _ = A.α j * dotProduct g (H.mulVec g) := by
            rw [hStep]
            simp [dotProduct_smul, dotProduct_comm]
  have hCurvaturePos :
      0 < dotProduct (broydenStep (E := Point) A j) (broydenSecant (fun i ↦ A.g i) j) := by
    rw [hCurvature]
    exact mul_pos hAlphaPos hQuadPos
  simpa [dotProduct, innerEuclidean_eq_dot] using! hCurvaturePos

/-- Helper for Chapter05 Theorem 5.2.4: once the stage-`j` matrix is positive definite, the
source scalar `μⱼ` collapses to the step-size ratio
`(yⱼᵀ Hⱼ yⱼ) * αⱼ / (sⱼᵀ yⱼ)` under exact line search. -/
lemma broydenClassMu_eq_curvatureRatio_of_generated
    (hRun : ∀ ψ : I, IsBroydenClassRun (run ψ) (params ψ))
    {ψ : I} {j : ℕ}
    (hGenerated : (run ψ).GeneratedThrough (j + 1))
    (hMatrixPosDef : ((run ψ).matrix j).PosDef) :
    broydenClassMu
        ((run ψ).matrix j) (((run ψ).matrix j)⁻¹)
        (broydenStep (fun i ↦ (run ψ).x i) j) (broydenSecant (fun i ↦ (run ψ).g i) j) =
      inner ℝ
          (broydenSecant (fun i ↦ (run ψ).g i) j)
          (((run ψ).matrix j).toEuclideanLin (broydenSecant (fun i ↦ (run ψ).g i) j)) *
        (run ψ).α j /
        inner ℝ
          (broydenStep (fun i ↦ (run ψ).x i) j)
          (broydenSecant (fun i ↦ (run ψ).g i) j) := by
  let A := run ψ
  let H := A.matrix j
  let s := broydenStep (E := Point) A j
  let y := broydenSecant (fun i ↦ A.g i) j
  let g := A.g j
  have hNotStopped : A.ε < ‖A.g j‖ := hGenerated j (Nat.lt_succ_self j)
  have hsyPos : 0 < dotProduct s y :=
    by
      simpa [dotProduct, innerEuclidean_eq_dot] using! stageCurvature_pos_of_generated hRun hGenerated hMatrixPosDef
  have hsy : dotProduct s y ≠ 0 := ne_of_gt hsyPos
  have hAlphaPos : 0 < A.α j := (A.stepSpec hNotStopped).2.1
  let _ : Invertible H := hMatrixPosDef.isUnit.invertible
  have hStep : s = -(A.α j) • H.toEuclideanLin g := by
    -- Rewrite the realized step through the canonical matrix-action direction formula.
    simpa [A, H, s, g] using broydenStep_eq_negAlphaMatrixGradient A hNotStopped
  have hInvApply : Matrix.toEuclideanLin H⁻¹ (Matrix.toEuclideanLin H g) = g := by
    -- Collapse the stage matrix followed by its inverse back to the current gradient.
    simpa [Matrix.toLpLin_apply, Matrix.mulVec_mulVec, Matrix.inv_mul_of_invertible,
      Matrix.one_mulVec]
      using congrArg (fun M : Matrix (Fin n) (Fin n) ℝ ↦ M.mulVec g.ofLp)
        (Matrix.inv_mul_of_invertible (A := H))
  have hInvStep : H⁻¹.toEuclideanLin s = -(A.α j) • g := by
    -- Push the realized-step identity through `H⁻¹` once.
    rw [hStep, LinearMap.map_smul]
    simp [hInvApply]
  have hOrth :
      dotProduct (A.g (j + 1)) s = 0 := by
    -- Exact line search makes the next gradient orthogonal to the realized step.
    simpa [A, s, broydenStep] using
      exactLineSearch_stepOrthogonal A
        (GeneralQuasiNewtonMethod.IsBroydenClassRun.exactLineSearch (hRun ψ))
        j
  have hSecantExpand :
      dotProduct s y = -dotProduct s g := by
    -- Normalize the secant once against the exact-line-search orthogonality.
    change dotProduct s (A.g (j + 1) - A.g j) = -dotProduct s g
    rw [dotProduct_sub]
    have hOrth' : dotProduct s (A.g (j + 1)) = 0 := by
      simpa [dotProduct_comm] using hOrth
    simp [g, hOrth']
  have hInvQuadratic :
      dotProduct s (H⁻¹.mulVec s) = A.α j * dotProduct s y := by
    -- The inverse quadratic term reduces to the step size times the strict curvature pairing.
    calc
      dotProduct s (H⁻¹.mulVec s) = dotProduct s (H⁻¹.toEuclideanLin s) := by rfl
      _ = dotProduct s (-(A.α j) • g) := by rw [hInvStep]; rfl
      _ = -(A.α j) * dotProduct s g := by simp [dotProduct_smul]
      _ = A.α j * dotProduct s y := by rw [hSecantExpand]; ring
  -- Route correction: replace the inverse quadratic factor in `μ` by the step-size ratio coming
  -- from exact line search, then cancel the remaining secant factor once.
  have hMuEq :
      broydenClassMu H H⁻¹ s y =
        dotProduct y (H.mulVec y) * A.α j / dotProduct s y := by
    calc
      broydenClassMu H H⁻¹ s y
          = dotProduct y (H.mulVec y) * dotProduct s (H⁻¹.mulVec s) / (dotProduct s y) ^ 2 := by
              simp [broydenClassMu]
      _ = dotProduct y (H.mulVec y) * (A.α j * dotProduct s y) / (dotProduct s y) ^ 2 := by
            rw [hInvQuadratic]
      _ = dotProduct y (H.mulVec y) * A.α j / dotProduct s y := by
            field_simp [hsy]

  simpa only [A, H, s, y, innerEuclidean_eq_dot] using! hMuEq

/-- Helper for Chapter05 Theorem 5.2.4: a positive-definite matrix action cancels against the
action of its inverse inside the Euclidean dot product. -/
lemma inverseActionDotProduct_eq_support
    (H : Matrix (Fin n) (Fin n) ℝ) (hH : H.PosDef) (u v : Point) :
    dotProduct (H.toEuclideanLin u) (H⁻¹.toEuclideanLin v) = dotProduct u v := by
  let _ : Invertible H := hH.isUnit.invertible
  have hSymm : H.IsSymm := by
    simpa using hH.isHermitian
  -- Move the matrix action across the dot product so the cancellation happens at `H * H⁻¹`.
  calc
    dotProduct (H.toEuclideanLin u) (H⁻¹.toEuclideanLin v)
        = (H.mulVec u.ofLp ᵥ* H⁻¹) ⬝ᵥ v.ofLp := by
            simpa using (Matrix.dotProduct_mulVec (H.mulVec u.ofLp) H⁻¹ v.ofLp)
    _ = (u.ofLp ᵥ* (H.transpose * H⁻¹)) ⬝ᵥ v.ofLp := by
          rw [Matrix.vecMul_mulVec]
    _ = (u.ofLp ᵥ* (H * H⁻¹)) ⬝ᵥ v.ofLp := by
          rw [hSymm.eq]
    _ = u.ofLp ⬝ᵥ v.ofLp := by
          simp [Matrix.mul_inv_of_invertible]
    _ = dotProduct u v := by
          rfl

/-- Helper for Chapter05 Theorem 5.2.4: evaluating the quadratic form of a rank-one outer
product returns the square of its support scalar. -/
lemma rankOneOuter_dotProduct_mulVec_eq_sq
    (x v : Point) :
    dotProduct x (Matrix.toEuclideanLin (Matrix.vecMulVec v v) x) =
      (dotProduct x v) ^ (2 : ℕ) := by
  -- Rewrite the rank-one action once and collapse the resulting scalar product to a square.
  rw [Matrix.toEuclideanLin, Matrix.toLpLin_apply]
  simp [Matrix.vecMulVec_mulVec, dotProduct_smul, dotProduct_comm]
  ring

/-- Helper for Chapter05 Theorem 5.2.4: the Broyden correction scalar on a test vector `x`
is exactly the projected residual `sᵀ z` after removing the `Hy`-component of `x`. -/
lemma broydenClassDirection_dotProduct_sq_eq_projectedResidual
    (H : Matrix (Fin n) (Fin n) ℝ) (s y x : Point)
    (hsy : dotProduct s y ≠ 0)
    (hyHy : 0 < dotProduct y (H.mulVec y)) :
    let p := dotProduct y (H.mulVec y)
    let α := dotProduct x (H.mulVec y) / p
    let z := x - α • y
    (dotProduct x (broydenClassDirection H s y)) ^ (2 : ℕ) =
      p * (dotProduct s z) ^ (2 : ℕ) / (dotProduct s y) ^ (2 : ℕ) := by
  dsimp
  have hExpand :
      dotProduct x (broydenClassDirection H s y) =
        Real.sqrt (dotProduct y (H.mulVec y)) *
          dotProduct s
            (x - (dotProduct x (H.mulVec y) / dotProduct y (H.mulVec y)) • y) /
          dotProduct s y := by
    -- Expand the Broyden direction once and collect the surviving projected residual.
    simp [broydenClassDirection, dotProduct_sub, dotProduct_smul, smul_dotProduct,
      dotProduct_comm]
    field_simp [hsy, hyHy.ne']
  rw [hExpand]
  -- Squaring removes the remaining square root and leaves the projected scalar quotient.
  field_simp [hsy]
  rw [Real.sq_sqrt (le_of_lt hyHy)]

/-- Helper for Chapter05 Theorem 5.2.4: on the `Hy`-orthogonal residual `z`, the projected
correction scalar is controlled by the sharp `μ - 1` factor. -/
lemma projectedResidual_sq_le_muGap_mul_quadForm
    (H : Matrix (Fin n) (Fin n) ℝ) (hH : H.PosDef) (s y z : Point)
    (hsy : dotProduct s y ≠ 0)
    (hz : dotProduct z (H.mulVec y) = 0) :
    dotProduct y (H.mulVec y) * (dotProduct s z) ^ (2 : ℕ) / (dotProduct s y) ^ (2 : ℕ) ≤
      (broydenClassMu H H⁻¹ s y - 1) * dotProduct z (H.mulVec z) := by
  -- Local instance justification (instance): the weighted `μ`-gap computation uses `H⁻¹`, and
  -- positive definiteness supplies that inverse only inside this local inequality.
  let _ : Invertible H := hH.isUnit.invertible
  let p := dotProduct y (H.mulVec y)
  let r := dotProduct s y
  let w := H⁻¹.toEuclideanLin s - (r / p) • y
  have hy : y ≠ 0 := right_ne_zero_of_dotProduct_ne_zero hsy
  have hyLp : y.ofLp ≠ 0 := by
    simpa using hy
  have hyHy : 0 < p := by
    -- Positive definiteness of `H` makes the `Hy` normalization factor strictly positive.
    simpa [p] using hH.dotProduct_mulVec_pos hyLp
  have hHw :
      H.mulVec w = s - (r / p) • H.mulVec y := by
    have hApply : H.toEuclideanLin (H⁻¹.toEuclideanLin s) = s := by
      -- Collapse the inverse action back to the original step vector.
      simpa [Matrix.toLpLin_apply, Matrix.mulVec_mulVec, Matrix.mul_inv_of_invertible,
        Matrix.one_mulVec]
        using congrArg (fun M : Matrix (Fin n) (Fin n) ℝ ↦ M.mulVec s.ofLp)
          (Matrix.mul_inv_of_invertible (A := H))
    -- Rewrite the image of `w` through the inverse cancellation and one linearity step.
    have hHwPoint : H.toEuclideanLin w = s - (r / p) • H.toEuclideanLin y := by
      dsimp [w]
      rw [(H.toEuclideanLin).map_sub, (H.toEuclideanLin).map_smul, hApply]
    ext i
    simpa [Matrix.toEuclideanLin, Matrix.toLpLin_apply] using
      congrArg (fun u : Point ↦ u i) hHwPoint
  have hSupport :
      dotProduct s z = dotProduct z (H.mulVec w) := by
    -- The `Hy`-orthogonality of `z` kills the projection term in `H w`.
    calc
      dotProduct s z = dotProduct z s := by rw [dotProduct_comm]
      _ = dotProduct z (H.mulVec w) := by
            rw [hHw]
            simp [dotProduct_sub, dotProduct_smul, dotProduct_comm, hz]
  have hzHz_nonneg : 0 ≤ dotProduct z (H.mulVec z) := by
    simpa [dotProduct] using hH.posSemidef.dotProduct_mulVec_nonneg z
  have hwHw_nonneg : 0 ≤ dotProduct w (H.mulVec w) := by
    simpa [dotProduct] using hH.posSemidef.dotProduct_mulVec_nonneg w
  have hCauchy :
      |dotProduct z (H.mulVec w)| ≤
        Real.sqrt (dotProduct z (H.mulVec z)) * Real.sqrt (dotProduct w (H.mulVec w)) := by
    -- Apply the weighted Cauchy-Schwarz inequality to `z` and the normalized support vector `w`.
    exact posDefMatrixCauchySchwarz H hH z w
  have hSqAbs :
      |dotProduct z (H.mulVec w)| ^ (2 : ℕ) ≤
        (Real.sqrt (dotProduct z (H.mulVec z)) * Real.sqrt (dotProduct w (H.mulVec w))) ^
          (2 : ℕ) := by
    exact (sq_le_sq₀ (abs_nonneg _) (by positivity)).2 hCauchy
  have hRightSq :
      (Real.sqrt (dotProduct z (H.mulVec z)) * Real.sqrt (dotProduct w (H.mulVec w))) ^
          (2 : ℕ) =
        dotProduct z (H.mulVec z) * dotProduct w (H.mulVec w) := by
    calc
      (Real.sqrt (dotProduct z (H.mulVec z)) * Real.sqrt (dotProduct w (H.mulVec w))) ^
          (2 : ℕ)
          = (Real.sqrt (dotProduct z (H.mulVec z))) ^ (2 : ℕ) *
              (Real.sqrt (dotProduct w (H.mulVec w))) ^ (2 : ℕ) := by
                ring
      _ = dotProduct z (H.mulVec z) * dotProduct w (H.mulVec w) := by
            rw [Real.sq_sqrt hzHz_nonneg, Real.sq_sqrt hwHw_nonneg]
  have hSq :
      (dotProduct s z) ^ (2 : ℕ) ≤
        dotProduct z (H.mulVec z) * dotProduct w (H.mulVec w) := by
    have hSq' :
        (dotProduct s z) ^ (2 : ℕ) ≤
          (Real.sqrt (dotProduct z (H.mulVec z)) * Real.sqrt (dotProduct w (H.mulVec w))) ^
            (2 : ℕ) := by
      simpa [hSupport, sq_abs] using hSqAbs
    exact hRightSq.symm ▸ hSq'
  have hInvSupport :
      dotProduct (H⁻¹.toEuclideanLin s) (H.mulVec y) = r := by
    -- Move `H` across the dot product once so the inverse action cancels back to `s`.
    calc
      dotProduct (H⁻¹.toEuclideanLin s) (H.mulVec y)
          = dotProduct y s := by
              simpa [dotProduct_comm] using inverseActionDotProduct_eq_support H hH y s
      _ = r := by
            simpa [r, dotProduct_comm]
  have hInvQuad :
      dotProduct (H⁻¹.toEuclideanLin s) s = dotProduct s (H⁻¹.mulVec s) := by
    rw [dotProduct_comm]
    rfl
  have hWQuad :
      dotProduct w (H.mulVec w) =
        dotProduct s (H⁻¹.mulVec s) - r ^ (2 : ℕ) / p := by
    -- Expand `wᵀ H w` and evaluate the mixed terms through the inverse-action cancellation.
    rw [hHw]
    calc
      dotProduct (H⁻¹.toEuclideanLin s - (r / p) • y) (s - (r / p) • H.mulVec y)
          = dotProduct (H⁻¹.toEuclideanLin s) s
              - (r / p) * dotProduct (H⁻¹.toEuclideanLin s) (H.mulVec y)
              - (r / p) * dotProduct y s
              + (r / p) ^ (2 : ℕ) * dotProduct y (H.mulVec y) := by
                simp [dotProduct_sub, dotProduct_smul, smul_dotProduct, pow_two]
                ring
      _ = dotProduct s (H⁻¹.mulVec s) - r ^ (2 : ℕ) / p := by
            rw [hInvQuad, hInvSupport]
            have hyr : dotProduct y s = r := by
              simpa [r, dotProduct_comm]
            rw [hyr]
            dsimp [p]
            field_simp [hsy, hyHy.ne']
            ring
  have hScaled :
      (p / r ^ (2 : ℕ)) * (dotProduct s z) ^ (2 : ℕ) ≤
        (p / r ^ (2 : ℕ)) * (dotProduct z (H.mulVec z) * dotProduct w (H.mulVec w)) := by
    -- Scale the Cauchy-Schwarz bound by the positive factor `p / r²`.
    exact mul_le_mul_of_nonneg_left hSq (div_nonneg hyHy.le (sq_nonneg r))
  have hTargetFromW :
      p * (dotProduct s z) ^ (2 : ℕ) / r ^ (2 : ℕ) ≤
        (p * dotProduct w (H.mulVec w) / r ^ (2 : ℕ)) * dotProduct z (H.mulVec z) := by
    simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using hScaled
  have hMuGap :
      p * dotProduct w (H.mulVec w) / r ^ (2 : ℕ) = broydenClassMu H H⁻¹ s y - 1 := by
    -- The quadratic form of `w` is exactly the sharp `μ - 1` gap.
    calc
      p * dotProduct w (H.mulVec w) / r ^ (2 : ℕ)
          = (p * dotProduct s (H⁻¹.mulVec s) - r ^ (2 : ℕ)) / r ^ (2 : ℕ) := by
              rw [hWQuad]
              field_simp [hyHy.ne', hsy]
      _ = broydenClassMu H H⁻¹ s y - 1 := by
            dsimp [p, r, broydenClassMu]
            field_simp [hsy, hyHy.ne']

  -- Substitute the `μ - 1` identity back into the scaled Cauchy-Schwarz estimate.
  calc
    dotProduct y (H.mulVec y) * (dotProduct s z) ^ (2 : ℕ) / (dotProduct s y) ^ (2 : ℕ)
        = p * (dotProduct s z) ^ (2 : ℕ) / r ^ (2 : ℕ) := by
            simp [p, r]
    _ ≤ (p * dotProduct w (H.mulVec w) / r ^ (2 : ℕ)) * dotProduct z (H.mulVec z) :=
          hTargetFromW
    _ = (broydenClassMu H H⁻¹ s y - 1) * dotProduct z (H.mulVec z) := by
          rw [hMuGap]

/-- Helper for Chapter05 Theorem 5.2.4: when the Broyden parameter is negative, the sharp
residual estimate controlled by `μ - 1` still makes the next inverse update positive definite. -/
lemma broydenClassInverseUpdate_posDef_of_negativeParameter
    (H : Matrix (Fin n) (Fin n) ℝ) (hH : H.PosDef) (s y : Point) (φ : ℝ)
    (hphi_neg : φ < 0)
    (hcurv : 0 < dotProduct s y)
    (hCoeff :
      0 <
        1 - φ + φ *
          broydenClassMu H H⁻¹ s y) :
    (broydenClassInverseUpdate H s y φ).PosDef := by
  have hHsymm : Matrix.IsSymm H := by
    simpa [isHermitian_iff_isSymm] using hH.isHermitian
  have hsy : dotProduct s y ≠ 0 := ne_of_gt hcurv
  have hy : y ≠ 0 := right_ne_zero_of_dotProduct_ne_zero hsy
  have hyLp : y.ofLp ≠ 0 := by
    simpa using hy
  have hyHy : 0 < dotProduct y (H.mulVec y) := by
    -- Positive definiteness of `H` supplies the DFP normalization factor on `y`.
    simpa using hH.dotProduct_mulVec_pos hyLp
  have hphi_nonpos : φ ≤ 0 := le_of_lt hphi_neg
  let μ := broydenClassMu H H⁻¹ s y
  have hUpdateHerm : (broydenClassInverseUpdate H s y φ).IsHermitian := by
    simpa [isHermitian_iff_isSymm] using broydenClassInverseUpdate_isSymm hHsymm s y φ
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hUpdateHerm ?_
  intro x hx
  let xPt : Point := (EuclideanSpace.equiv (Fin n) ℝ).symm x
  have hxPt : xPt ≠ 0 := by
    simpa [xPt] using hx
  change 0 < dotProduct xPt ((broydenClassInverseUpdate H s y φ).mulVec xPt)
  let p := dotProduct y (H.mulVec y)
  let α := dotProduct xPt (H.mulVec y) / p
  let z := xPt - α • y
  let v := broydenClassDirection H s y
  let sec := (dotProduct s xPt) ^ (2 : ℕ) / dotProduct s y
  let corr := p * (dotProduct s z) ^ (2 : ℕ) / (dotProduct s y) ^ (2 : ℕ)
  have hz : dotProduct z (H.mulVec y) = 0 := by
    -- The residual `z` was chosen precisely to be `Hy`-orthogonal.
    dsimp [z, α, p]
    simp [dotProduct_sub, dotProduct_smul, dotProduct_comm]
    field_simp [hyHy.ne']
    ring
  have hDfpQuad :
      dotProduct xPt ((dfpInverseUpdate H s y).mulVec xPt) =
        dotProduct z (H.mulVec z) + sec := by
    -- Rewrite the DFP quadratic form through the completed-square normal form.
    simpa [z, α, p, sec] using
      dfpInverseUpdate_dotProduct_mulVec_eq_completedSquare H s y xPt hHsymm hsy hyHy.ne'
  have hDirQuad :
      (dotProduct xPt v) ^ (2 : ℕ) = corr := by
    -- The Broyden correction term depends only on the projected residual `sᵀ z`.
    simpa [v, z, α, p, corr] using
      broydenClassDirection_dotProduct_sq_eq_projectedResidual H s y xPt hsy hyHy
  have hRankBase :
      dotProduct xPt ((Matrix.vecMulVec v v).mulVec xPt) = (dotProduct xPt v) ^ (2 : ℕ) := by
    simpa [Matrix.toEuclideanLin, Matrix.toLpLin_apply] using
      rankOneOuter_dotProduct_mulVec_eq_sq xPt v
  have hRankQuad :
      dotProduct xPt (((φ • Matrix.vecMulVec v v)).mulVec xPt) = φ * corr := by
    -- Evaluate the Broyden rank-one correction on `xPt` and substitute the projected scalar.
    calc
      dotProduct xPt (((φ • Matrix.vecMulVec v v)).mulVec xPt)
          = φ * dotProduct xPt ((Matrix.vecMulVec v v).mulVec xPt) := by
              simp [dotProduct_smul, Matrix.smul_mulVec]
      _ = φ * (dotProduct xPt v) ^ (2 : ℕ) := by rw [hRankBase]
      _ = φ * corr := by rw [hDirQuad]
  have hUpdateQuad :
      dotProduct xPt ((broydenClassInverseUpdate H s y φ).mulVec xPt) =
        dotProduct z (H.mulVec z) + sec + φ * corr := by
    -- Route correction: expand the update through the imported `DFP + φ • v vᵀ` normal form.
    rw [broydenClassInverseUpdate_eq_dfpInverseUpdate_add H hHsymm s y φ hsy hyHy]
    calc
      dotProduct xPt ((dfpInverseUpdate H s y + φ • Matrix.vecMulVec v v).mulVec xPt)
          = dotProduct xPt ((dfpInverseUpdate H s y).mulVec xPt) +
              dotProduct xPt (((φ • Matrix.vecMulVec v v)).mulVec xPt) := by
                simp [Matrix.add_mulVec, dotProduct_add]
      _ = dotProduct z (H.mulVec z) + sec + φ * corr := by
            rw [hDfpQuad, hRankQuad]
  have hSecNonneg : 0 ≤ sec := by
    -- The secant square keeps its nonnegative sign because `sᵀ y > 0`.
    dsimp [sec]
    exact div_nonneg (sq_nonneg _) hcurv.le
  have hGap :
      corr ≤ (μ - 1) * dotProduct z (H.mulVec z) := by
    -- The only negative contribution is controlled by the sharp `μ - 1` residual bound.
    simpa [μ, corr, p, z] using
      projectedResidual_sq_le_muGap_mul_quadForm H hH s y z hsy hz
  by_cases hz0 : z = 0
  · have hSecPos : 0 < sec := by
      have hxEq : xPt = α • y := by
        exact sub_eq_zero.mp hz0
      have hα_ne : α ≠ 0 := by
        intro hα
        apply hxPt
        rw [hxEq, hα]
        simp
      have hsx_ne : dotProduct s xPt ≠ 0 := by
        rw [hxEq]
        simp [α, hα_ne, hsy]
      -- When the residual vanishes, the secant square still stays strictly positive.
      dsimp [sec]
      exact div_pos (sq_pos_of_ne_zero hsx_ne) hcurv
    have hGoal :
        0 < dotProduct xPt ((broydenClassInverseUpdate H s y φ).mulVec xPt) := by
      rw [hUpdateQuad]
      simpa [corr, sec, z, hz0] using hSecPos
    exact hGoal
  · have hzLp : z.ofLp ≠ 0 := by
      intro hZero
      apply hz0
      exact WithLp.ofLp_injective (p := 2) hZero
    have hBasePos : 0 < dotProduct z (H.mulVec z) := by
      -- The projected residual is nonzero here, so positive definiteness gives a strict base
      -- quadratic term.
      simpa [z] using hH.dotProduct_mulVec_pos hzLp
    have hCorrectionLower :
        φ * ((μ - 1) * dotProduct z (H.mulVec z)) ≤ φ * corr := by
      exact mul_le_mul_of_nonpos_left hGap hphi_nonpos
    have hLower :
        (1 - φ + φ * μ) * dotProduct z (H.mulVec z) + sec ≤
          dotProduct xPt ((broydenClassInverseUpdate H s y φ).mulVec xPt) := by
      rw [hUpdateQuad]
      nlinarith [hCorrectionLower]
    have hGoalLower :
        0 < (1 - φ + φ * μ) * dotProduct z (H.mulVec z) + sec := by
      exact add_pos_of_pos_of_nonneg
        (mul_pos (by simpa [μ] using hCoeff) hBasePos)
        hSecNonneg
    have hGoal :
        0 < dotProduct xPt ((broydenClassInverseUpdate H s y φ).mulVec xPt) :=
      lt_of_lt_of_le hGoalLower hLower
    exact hGoal

/-- Helper for Chapter05 Theorem 5.2.4: positive definiteness of the current stage, strict
curvature, and the source coefficient condition `0 < 1 - φ + φ * μ` force positive definiteness
of the next Broyden inverse update. -/
lemma broydenClassInverseUpdate_posDef_of_positiveCorrectionCoefficient
    (H : Matrix (Fin n) (Fin n) ℝ) (hH : H.PosDef) (s y : Point) (φ : ℝ)
    (hcurv : 0 < dotProduct s y)
    (hCoeff :
      0 <
        1 - φ + φ *
          broydenClassMu H H⁻¹ s y) :
    (broydenClassInverseUpdate H s y φ).PosDef := by
  -- Split on the sign of `φ` and apply the corresponding Broyden-class positivity criterion.
  by_cases hphi : 0 ≤ φ
  · exact local_broydenClassInverseUpdate_posDef_of_nonnegativeParameter H hH s y φ hphi hcurv
  · exact
      broydenClassInverseUpdate_posDef_of_negativeParameter
        H hH s y φ (lt_of_not_ge hphi) hcurv hCoeff

variable {f : EuclideanSpace ℝ (Fin n) → ℝ}

variable {I : Type} {params : I → ℕ → ℝ}
variable {run : I → GeneralQuasiNewtonMethod f}
variable {φ φ' : I}
variable {x0 : (EuclideanSpace ℝ (Fin n))}
variable {H0 : Matrix (Fin n) (Fin n) ℝ}
variable {select : ℕ → (EuclideanSpace ℝ (Fin n)) → (EuclideanSpace ℝ (Fin n)) → ℝ}

/-- Helper for Chapter05 Theorem 5.2.4: every generated Broyden-class prefix keeps the current
inverse matrix positive definite once the stage parameters stay above the source degenerate
value. -/
lemma matrixPosDef_of_generatedPrefix
    (hInitialMatrix : ∀ ψ : I, (run ψ).matrix 0 = H0)
    (hRun : ∀ ψ : I, IsBroydenClassRun (run ψ) (params ψ))
    (hParameterLower : ∀ ψ, Admissible (run ψ) (params ψ))
    (hMatrix0PosDef : H0.PosDef)
    {ψ : I} {j : ℕ}
    (hGenerated : (run ψ).GeneratedThrough (j + 1)) :
    ((run ψ).matrix j).PosDef := by
  induction j with
  | zero =>
      -- The generated prefix starts from the common positive-definite initial matrix `H₀`.
      simpa [hInitialMatrix ψ] using hMatrix0PosDef
  | succ k ih =>
      have hGeneratedPrev : (run ψ).GeneratedThrough (k + 1) :=
        generatedThrough_of_le hGenerated (Nat.le_succ _)
      have hGeneratedCore : (run ψ).GeneratedThrough k :=
        generatedThrough_of_le hGeneratedPrev (Nat.le_succ _)
      have hNotStopped : (run ψ).ε < ‖(run ψ).g k‖ :=
        hGenerated k (by omega)
      have hMatrixPosDef : ((run ψ).matrix k).PosDef := ih hGeneratedPrev
      have hCurv :
          0 <
            dotProduct
              (broydenStep (E := Point) (run ψ) k)
              (broydenSecant (E := Point) (run ψ).g k) :=
        by
          simpa [dotProduct, innerEuclidean_eq_dot] using
            stageCurvature_pos_of_generated hRun hGeneratedPrev hMatrixPosDef
      have hCoeff :
          0 <
            1 - params ψ k + params ψ k *
              broydenClassMu
                ((run ψ).matrix k) (((run ψ).matrix k)⁻¹)
                (broydenStep (E := Point) (run ψ) k)
                (broydenSecant (E := Point) (run ψ).g k) := by
        exact parameterLower_gives_positiveCorrectionCoefficient hRun hParameterLower
          hNotStopped hMatrixPosDef
      -- Route correction: close the successor step through the one-step positivity bridge on the
      -- actual Broyden inverse update, instead of trying to compare coefficients manually inside
      -- the induction.
      rw [GeneralQuasiNewtonMethod.IsBroydenClassRun.update_eq (hRun ψ) k hNotStopped]
      exact
        broydenClassInverseUpdate_posDef_of_positiveCorrectionCoefficient
          ((run ψ).matrix k)
          hMatrixPosDef
          (broydenStep (E := Point) (run ψ) k)
          (broydenSecant (E := Point) (run ψ).g k)
          (params ψ k)
          hCurv
          hCoeff

/-- Helper for Chapter05 Theorem 5.2.4: exact line search reduces the auxiliary BFGS action on
the next gradient to the stage-`k` matrix action plus the single secant term that survives after
the realized-step orthogonality kills the `s sᵀ` and `H * y sᵀ` parts of the expanded BFGS
formula. -/
lemma bfgsSearchDirection_raw
    (hRun : ∀ ψ : I, IsBroydenClassRun (run ψ) (params ψ))
    {ψ : I} {k : ℕ}
    (hGenerated : (run ψ).GeneratedThrough (k + 2)) :
    -(broydenClassBfgsMatrix (run ψ) k).toEuclideanLin ((run ψ).g (k + 1)) =
      (dotProduct
          (broydenSecant (fun i ↦ (run ψ).g i) k)
          (((run ψ).matrix k).mulVec ((run ψ).g (k + 1))) /
        dotProduct
          (broydenStep (fun i ↦ (run ψ).x i) k)
          (broydenSecant (fun i ↦ (run ψ).g i) k)) •
        broydenStep (E := Point) (run ψ) k
        - ((run ψ).matrix k).toEuclideanLin ((run ψ).g (k + 1)) := by
  let A := run ψ
  let s := broydenStep (E := Point) A k
  let y := broydenSecant (fun i ↦ A.g i) k
  let g := A.g (k + 1)
  have hNotStopped : A.ε < ‖A.g k‖ := by
    -- The generated prefix records that stage `k` is still nonterminal.
    exact hGenerated k (Nat.lt_succ_of_lt (Nat.lt_succ_self k))
  have hOrth : dotProduct g s = 0 := by
    -- Exact line search makes the new gradient orthogonal to the realized step.
    simpa [A, g, s, broydenStep] using
      exactLineSearch_stepOrthogonal A
        (GeneralQuasiNewtonMethod.IsBroydenClassRun.exactLineSearch (hRun ψ))
        k
  -- Route correction: expand the auxiliary BFGS update once and let the realized-step
  -- orthogonality kill the two terms containing `dotProduct s g`.
  have hsg : dotProduct s g = 0 := (dotProduct_comm _ _).trans hOrth
  change -(bfgsInverseUpdate (A.matrix k) s y).toEuclideanLin g =
    (dotProduct y ((A.matrix k).mulVec g) / dotProduct s y) • s - (A.matrix k).toEuclideanLin g
  rw [bfgsInverseUpdate_eq_expandedForm]
  ext i
  simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.sub_mulVec,
    Matrix.add_mulVec, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, Matrix.vecMulVec_mulVec,
    hsg, zero_smul, Matrix.mulVec_zero, add_zero]
  simp [div_eq_mul_inv]
  ring

/-- Helper for Chapter05 Theorem 5.2.4: after exact line search kills the old-gradient
component, the auxiliary BFGS search direction at stage `k + 1` is a positive scalar multiple of
the Chapter 5 correction vector built from the stage-`k` Broyden data. -/
lemma bfgsSearchDirection_eq_smul_correctionVector
    (hInitialMatrix : ∀ ψ : I, (run ψ).matrix 0 = H0)
    (hRun : ∀ ψ : I, IsBroydenClassRun (run ψ) (params ψ))
    (hMatrix0PosDef : H0.PosDef)
    {ψ : I} {k : ℕ}
    (hGenerated : (run ψ).GeneratedThrough (k + 2))
    (hMatrixPosDef : ((run ψ).matrix k).PosDef) :
    -(broydenClassBfgsMatrix (run ψ) k).toEuclideanLin ((run ψ).g (k + 1)) =
      Real.sqrt
          (dotProduct
            (broydenSecant (fun i ↦ (run ψ).g i) k)
            (((run ψ).matrix k).mulVec (broydenSecant (fun i ↦ (run ψ).g i) k))) •
        broydenClassDirection
          ((run ψ).matrix k)
          (broydenStep (E := Point) (run ψ) k)
          (broydenSecant (fun i ↦ (run ψ).g i) k) := by
  let A := run ψ
  let H := A.matrix k
  let s := broydenStep (E := Point) A k
  let y := broydenSecant (fun i ↦ A.g i) k
  let g := A.g (k + 1)
  have hNotStopped : A.ε < ‖A.g k‖ := by
    -- The generated prefix records that stage `k` is still nonterminal.
    exact hGenerated k (Nat.lt_succ_of_lt (Nat.lt_succ_self k))
  have hAlphaPos : 0 < A.α k := (A.stepSpec hNotStopped).2.1
  have hStep : s = -(A.α k) • H.toEuclideanLin (A.g k) := by
    -- Rewrite the realized step in the canonical matrix-action spelling.
    simpa [A, H, s] using broydenStep_eq_negAlphaMatrixGradient A hNotStopped
  have hy : y ≠ 0 := by
    have hsy : dotProduct s y ≠ 0 := by
      simpa only [innerEuclidean_eq_dot] using!
        GeneralQuasiNewtonMethod.IsBroydenClassRun.secant_inner_ne_zero (hRun ψ) k hNotStopped
    exact right_ne_zero_of_dotProduct_ne_zero hsy
  have hyLp : y.ofLp ≠ 0 := by
    simpa using hy
  have hyHy :
      0 < dotProduct y (H.mulVec y) := by
    -- Positive definiteness supplies the normalization factor in the correction direction.
    simpa [H, y] using hMatrixPosDef.dotProduct_mulVec_pos hyLp
  have hHgkNeg : (A.α k)⁻¹ • s = -H.toEuclideanLin (A.g k) := by
    -- Divide the realized-step identity by the positive step size once.
    have hScaled := congrArg ((A.α k)⁻¹ • ·) hStep
    simpa [smul_smul, hAlphaPos.ne', one_smul] using hScaled
  have hHgk : H.toEuclideanLin (A.g k) = -((A.α k)⁻¹) • s := by
    -- Move the minus sign to the scalar coefficient.
    have hNeg := congrArg Neg.neg hHgkNeg
    simpa [neg_smul] using! hNeg.symm
  have hHg : H.toEuclideanLin g = H.toEuclideanLin y - (A.α k)⁻¹ • s := by
    -- Expand `g_{k + 1} = y_k + g_k` and substitute the old-gradient action.
    calc
      H.toEuclideanLin g = H.toEuclideanLin (y + A.g k) := by
        simp [g, y, broydenSecant, sub_eq_add_neg, add_comm, add_left_comm, add_assoc]
      _ = H.toEuclideanLin y + H.toEuclideanLin (A.g k) := by
            rw [(H.toEuclideanLin).map_add]
      _ = H.toEuclideanLin y - (A.α k)⁻¹ • s := by rw [hHgk, neg_smul, ← sub_eq_add_neg]
  have hDot :
      dotProduct y (H.mulVec g) =
        dotProduct y (H.mulVec y) - (A.α k)⁻¹ * dotProduct s y := by
    -- The only extra term in `H g_{k + 1}` comes from the old gradient contribution.
    calc
      dotProduct y (H.mulVec g)
          = dotProduct y (H.toEuclideanLin g) := by rfl
      _ = dotProduct y (H.toEuclideanLin y - (A.α k)⁻¹ • s) := by rw [hHg]; rfl
      _ = dotProduct y (H.mulVec y) - (A.α k)⁻¹ * dotProduct s y := by
            simp [dotProduct_sub, dotProduct_smul, dotProduct_comm]
  -- Route correction: normalize the raw BFGS formula to the source correction-vector owner.
  calc
    -(broydenClassBfgsMatrix (run ψ) k).toEuclideanLin ((run ψ).g (k + 1))
        = ((dotProduct y (H.mulVec g) / dotProduct s y) • s - H.toEuclideanLin g) := by
            simpa [A, H, s, y, g] using bfgsSearchDirection_raw hRun hGenerated
    _ = ((dotProduct y (H.mulVec y) / dotProduct s y) • s - H.toEuclideanLin y) := by
          rw [hDot, hHg]
          have hsy : dotProduct s y ≠ 0 := by
            simpa only [innerEuclidean_eq_dot] using!
              GeneralQuasiNewtonMethod.IsBroydenClassRun.secant_inner_ne_zero (hRun ψ) k hNotStopped
          rw [sub_div, mul_div_cancel_right₀ _ hsy, sub_smul]
          abel
    _ = Real.sqrt (dotProduct y (H.mulVec y)) • broydenClassDirection H s y := by
          conv_rhs => rw [broydenClassDirection, smul_smul, Real.mul_self_sqrt hyHy.le, smul_sub,
            smul_smul, smul_smul, mul_inv_cancel₀ hyHy.ne', one_smul]
          rw [div_eq_mul_inv]

set_option maxHeartbeats 420000 in
/-- Helper for Chapter05 Theorem 5.2.4: once the stage-`k` matrix is positive definite, the
next Broyden search direction is a positive scalar multiple of the common frozen stage-`k`
auxiliary BFGS search seed. This is the source `(5.2.21)` bridge that isolates the current
parameter `φ k` into one positive ray coefficient. -/
lemma nextDirection_eq_pos_smul_bfgsSearch
    (hInitialMatrix : ∀ ψ : I, (run ψ).matrix 0 = H0)
    (hRun : ∀ ψ : I, IsBroydenClassRun (run ψ) (params ψ))
    (hParameterLower : ∀ ψ, Admissible (run ψ) (params ψ))
    (hMatrix0PosDef : H0.PosDef)
    {ψ : I} {k : ℕ}
    (hGenerated : (run ψ).GeneratedThrough (k + 2))
    (hMatrixPosDef : ((run ψ).matrix k).PosDef) :
    ∃ c : ℝ, 0 < c ∧
      (run ψ).d (k + 1) =
        c • (-(broydenClassBfgsMatrix (run ψ) k).toEuclideanLin ((run ψ).g (k + 1))) := by
  let A := run ψ
  let H := A.matrix k
  let s := broydenStep (E := Point) A k
  let y := broydenSecant (E := Point) A.g k
  let g := A.g (k + 1)
  let v := broydenClassDirection H s y
  let μ := broydenClassMu H H⁻¹ s y
  have hGeneratedPrev : A.GeneratedThrough (k + 1) :=
    generatedThrough_of_le hGenerated (Nat.le_succ (k + 1))
  have hNotStopped : A.ε < ‖A.g k‖ := hGenerated k (Nat.lt_succ_of_lt (Nat.lt_succ_self k))
  have hNotStoppedNext : A.ε < ‖A.g (k + 1)‖ := hGenerated (k + 1) (Nat.lt_succ_self (k + 1))
  have hAlphaPos : 0 < A.α k := (A.stepSpec hNotStopped).2.1
  have hCurvPos : 0 < dotProduct s y := by
    simpa [A, s, y, dotProduct, innerEuclidean_eq_dot] using!
      stageCurvature_pos_of_generated hRun hGeneratedPrev hMatrixPosDef
  have hsy : dotProduct s y ≠ 0 := ne_of_gt hCurvPos
  have hy : y ≠ 0 := right_ne_zero_of_dotProduct_ne_zero hsy
  have hyLp : y.ofLp ≠ 0 := by
    simpa using hy
  have hyHyPos : 0 < dotProduct y (H.mulVec y) := by
    -- Positive definiteness supplies the normalization factor in the correction direction.
    simpa [A, H, y] using hMatrixPosDef.dotProduct_mulVec_pos hyLp
  have hStageMatrix :
      A.matrix (k + 1) =
        broydenClassBfgsMatrix A k + (params ψ k - 1) • Matrix.vecMulVec v v := by
    -- Normalize the current stage matrix once to `BFGS + rank-one correction`.
    simpa [A, H, s, y, v] using
      stageMatrix_eq_bfgsPlusCorrection hInitialMatrix hRun hMatrix0PosDef hGeneratedPrev
        hMatrixPosDef
  have hBfgsSeed :
      -(broydenClassBfgsMatrix A k).toEuclideanLin g =
        Real.sqrt (dotProduct y (H.mulVec y)) • v := by
    -- Freeze the common BFGS seed in the correction-direction spelling.
    simpa [A, H, s, y, g, v] using
      bfgsSearchDirection_eq_smul_correctionVector
        hInitialMatrix hRun hMatrix0PosDef hGenerated hMatrixPosDef
  have hOrth : dotProduct s g = 0 := by
    -- Exact line search makes the next gradient orthogonal to the realized step.
    simpa [A, s, g, broydenStep, dotProduct_comm] using
      exactLineSearch_stepOrthogonal A
        (GeneralQuasiNewtonMethod.IsBroydenClassRun.exactLineSearch (hRun ψ))
        k
  have hStep : s = -(A.α k) • H.toEuclideanLin (A.g k) := by
    -- Rewrite the realized step through the canonical stage-`k` matrix action.
    simpa [A, H, s] using broydenStep_eq_negAlphaMatrixGradient A hNotStopped
  have hHgkNeg : (A.α k)⁻¹ • s = -H.toEuclideanLin (A.g k) := by
    -- Divide the realized-step identity by the positive step size once.
    have hScaled := congrArg ((A.α k)⁻¹ • ·) hStep
    simpa [smul_smul, hAlphaPos.ne', one_smul] using hScaled
  have hHgk : H.toEuclideanLin (A.g k) = -((A.α k)⁻¹) • s := by
    -- Move the minus sign to the scalar coefficient.
    have hNeg := congrArg Neg.neg hHgkNeg
    simpa [neg_smul] using! hNeg.symm
  have hHg : H.toEuclideanLin g = H.toEuclideanLin y - (A.α k)⁻¹ • s := by
    -- Expand `g_{k + 1} = y_k + g_k` and substitute the old-gradient action.
    calc
      H.toEuclideanLin g = H.toEuclideanLin (y + A.g k) := by
        simp [g, y, broydenSecant, sub_eq_add_neg, add_comm, add_left_comm, add_assoc]
      _ = H.toEuclideanLin y + H.toEuclideanLin (A.g k) := by
            rw [(H.toEuclideanLin).map_add]
      _ = H.toEuclideanLin y - (A.α k)⁻¹ • s := by rw [hHgk, neg_smul, ← sub_eq_add_neg]
  have hDotYG :
      dotProduct y (H.mulVec g) =
        dotProduct y (H.mulVec y) - (A.α k)⁻¹ * dotProduct s y := by
    -- The only extra term in `H g_{k + 1}` comes from the old gradient contribution.
    calc
      dotProduct y (H.mulVec g) = dotProduct y (H.toEuclideanLin g) := by rfl
      _ = dotProduct y (H.toEuclideanLin y - (A.α k)⁻¹ • s) := by rw [hHg]; rfl
      _ = dotProduct y (H.mulVec y) - (A.α k)⁻¹ * dotProduct s y := by
            simp [dotProduct_sub, dotProduct_smul, dotProduct_comm]
  have hMuEq :
      μ = dotProduct y (H.mulVec y) * A.α k / dotProduct s y := by
    -- Replace the inverse quadratic factor in `μ` by the exact-line-search step-size ratio.
    simpa only [A, H, s, y, μ, innerEuclidean_eq_dot] using!
      broydenClassMu_eq_curvatureRatio_of_generated hRun hGeneratedPrev hMatrixPosDef
  have hMuGe : 1 ≤ μ := by
    -- Positive definiteness of the stage-`k` matrix gives the weighted Cauchy-Schwarz bound.
    simpa [A, H, s, y, μ] using broydenClassMu_ge_one_of_posDef H hMatrixPosDef s y hsy
  have hMuPos : 0 < μ := lt_of_lt_of_le zero_lt_one hMuGe
  have hNumeratorPos : 0 < 1 - params ψ k + params ψ k * μ := by
    -- The source lower bound is already normalized to the ray coefficient numerator.
    simpa [A, H, s, y, μ] using
      parameterLower_gives_positiveCorrectionCoefficient hRun hParameterLower hNotStopped
        hMatrixPosDef
  have hDotYGμ :
      dotProduct y (H.mulVec g) =
        dotProduct y (H.mulVec y) * (μ - 1) / μ := by
    -- Normalize the surviving scalar in the BFGS seed to the source `μ` parameter.
    rw [hDotYG, hMuEq]
    field_simp [hsy, hAlphaPos.ne', hyHyPos.ne', hMuPos.ne']

  have hVg :
      dotProduct v g = -((μ - 1) / μ) * Real.sqrt (dotProduct y (H.mulVec y)) := by
    -- Compute the correction-direction pairing with the next gradient in the `Matrix.toEuclideanLin`
    -- spelling world, using exact-line-search orthogonality to kill the `s` term.
    calc
      dotProduct v g
          = Real.sqrt (dotProduct y (H.mulVec y)) *
              (dotProduct s g / dotProduct s y -
                dotProduct y (H.mulVec g) / dotProduct y (H.mulVec y)) := by
                have hs : H.IsSymm := by
                  simpa [Matrix.IsSymm, Matrix.IsHermitian] using hMatrixPosDef.isHermitian
                have hpair : dotProduct (H.toEuclideanLin y) g = dotProduct y (H.mulVec g) := by
                  change (H *ᵥ y.ofLp) ⬝ᵥ g.ofLp = _
                  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hs.eq]
                simp only [v, broydenClassDirection, WithLp.ofLp_smul, WithLp.ofLp_sub,
                  smul_dotProduct, sub_dotProduct, hpair, smul_eq_mul, div_eq_mul_inv]
                ring
      _ = -(dotProduct y (H.mulVec g)) / Real.sqrt (dotProduct y (H.mulVec y)) := by
            rw [hOrth]
            field_simp [hyHyPos.ne']
            rw [Real.sq_sqrt hyHyPos.le]
            ring
      _ = -((μ - 1) / μ) * Real.sqrt (dotProduct y (H.mulVec y)) := by
            rw [hDotYGμ]
            have hSqrtNe : Real.sqrt (dotProduct y (H.mulVec y)) ≠ 0 :=
              Real.sqrt_ne_zero'.2 hyHyPos
            field_simp [hSqrtNe, hyHyPos.ne', hMuPos.ne']
            rw [Real.sq_sqrt (le_of_lt hyHyPos)]
            ring
  have hOuterApply :
      (Matrix.vecMulVec v v).toEuclideanLin g = dotProduct v g • v := by
    -- Evaluate the rank-one correction on the next gradient once.
    ext i
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.vecMulVec_mulVec]
  refine ⟨(1 - params ψ k + params ψ k * μ) / μ, div_pos hNumeratorPos hMuPos, ?_⟩
  -- Route correction: isolate the frozen BFGS seed first, then collect the current-parameter
  -- dependence into the positive scalar `(1 - params ψ k + params ψ k * μ) / μ`.
  calc
    A.d (k + 1) = -(A.matrix (k + 1)).toEuclideanLin g := by
      rw [A.direction_eq_matrix hNotStoppedNext]
    _ = -((broydenClassBfgsMatrix A k + (params ψ k - 1) • Matrix.vecMulVec v v).toEuclideanLin g) := by
          rw [hStageMatrix]
    _ = Real.sqrt (dotProduct y (H.mulVec y)) • v - (params ψ k - 1) • ((dotProduct v g) • v) := by
          rw [← hBfgsSeed, ← hOuterApply]
          ext i
          simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.add_mulVec,
            Matrix.smul_mulVec, sub_eq_add_neg]
          exact add_comm _ _
    _ = (Real.sqrt (dotProduct y (H.mulVec y)) - (params ψ k - 1) * dotProduct v g) • v := by
          conv_rhs => rw [sub_smul, mul_smul]
    _ = (((1 - params ψ k + params ψ k * μ) / μ) * Real.sqrt (dotProduct y (H.mulVec y))) • v := by
          rw [hVg]
          field_simp [hMuPos.ne']
          ring
    _ = ((1 - params ψ k + params ψ k * μ) / μ) • (Real.sqrt (dotProduct y (H.mulVec y)) • v) := by
          rw [smul_smul]
    _ = ((1 - params ψ k + params ψ k * μ) / μ) •
          (-(broydenClassBfgsMatrix A k).toEuclideanLin g) := by
            rw [← hBfgsSeed]

/-- Helper for Chapter05 Theorem 5.2.4: once the stage-`k` matrix is positive definite, the
realized stage-`k + 1` step is the selector-applied displacement along the common frozen
auxiliary BFGS seed. This packages the source `(5.2.21)` positive-ray statement into an actual
equality of realized steps. -/
lemma broydenStep_succ_eq_selectedSeed
    (hSelect :
      ∀ (ψ : I) (j : ℕ), (run ψ).ε < ‖(run ψ).g j‖ →
        (run ψ).α j = select j ((run ψ).x j) ((run ψ).d j))
    (hSelect_ray :
      ∀ (j : ℕ) (x d : EuclideanSpace ℝ (Fin n)) (c : ℝ), 0 < c →
        select j x (c • d) • (c • d) = select j x d • d)
    (hInitialMatrix : ∀ ψ : I, (run ψ).matrix 0 = H0)
    (hRun : ∀ ψ : I, IsBroydenClassRun (run ψ) (params ψ))
    (hParameterLower : ∀ ψ, Admissible (run ψ) (params ψ))
    (hMatrix0PosDef : H0.PosDef)
    {ψ : I} {k : ℕ}
    (hGenerated : (run ψ).GeneratedThrough (k + 2))
    (hMatrixPosDef : ((run ψ).matrix k).PosDef) :
    let q := -(broydenClassBfgsMatrix (run ψ) k).toEuclideanLin ((run ψ).g (k + 1))
    broydenStep (E := Point) (run ψ) (k + 1) = select (k + 1) ((run ψ).x (k + 1)) q • q := by
  dsimp
  let A := run ψ
  let q := -(broydenClassBfgsMatrix A k).toEuclideanLin (A.g (k + 1))
  have hNotStoppedNext : A.ε < ‖A.g (k + 1)‖ := hGenerated (k + 1) (Nat.lt_succ_self (k + 1))
  have hStep :
      broydenStep (E := Point) A (k + 1) = A.α (k + 1) • A.d (k + 1) := by
    have hUpdate : A (k + 2) = A (k + 1) + A.α (k + 1) • A.d (k + 1) :=
      (A.stepSpec hNotStoppedNext).2.2.1
    calc
      broydenStep (E := Point) A (k + 1) = A (k + 2) - A (k + 1) := by rfl
      _ = (A (k + 1) + A.α (k + 1) • A.d (k + 1)) - A (k + 1) := by rw [hUpdate]
      _ = A.α (k + 1) • A.d (k + 1) := by abel
  obtain ⟨c, hc, hd⟩ :=
    nextDirection_eq_pos_smul_bfgsSearch
      hInitialMatrix hRun hParameterLower hMatrix0PosDef hGenerated hMatrixPosDef
  have hAlpha :
      A.α (k + 1) = select (k + 1) (A.x (k + 1)) (A.d (k + 1)) :=
    hSelect ψ (k + 1) hNotStoppedNext
  -- Rewrite the realized step through the positive ray `A.d (k + 1) = c • q` and use the
  -- selector invariance under positive rescaling.
  calc
    broydenStep (E := Point) A (k + 1) = A.α (k + 1) • A.d (k + 1) := hStep
    _ = select (k + 1) (A.x (k + 1)) (c • q) • (c • q) := by rw [hAlpha, hd]
    _ = select (k + 1) (A.x (k + 1)) q • q := hSelect_ray (k + 1) (A.x (k + 1)) q c hc

/-- Helper for Chapter05 Theorem 5.2.4: once the stage-`k` matrix is positive definite, the
stage-`k + 1` Broyden matrix differs from the common auxiliary BFGS seed only by a rank-one
outer product along the realized next step. -/
lemma stageMatrix_eq_bfgsPlusNextStepOuter
    (hInitialMatrix : ∀ ψ : I, (run ψ).matrix 0 = H0)
    (hRun : ∀ ψ : I, IsBroydenClassRun (run ψ) (params ψ))
    (hParameterLower : ∀ ψ, Admissible (run ψ) (params ψ))
    (hMatrix0PosDef : H0.PosDef)
    {ψ : I} {k : ℕ}
    (hGenerated : (run ψ).GeneratedThrough (k + 2))
    (hMatrixPosDef : ((run ψ).matrix k).PosDef) :
    ∃ a : ℝ,
      (run ψ).matrix (k + 1) =
        broydenClassBfgsMatrix (run ψ) k +
          a •
            Matrix.vecMulVec
              (broydenStep (fun i ↦ (run ψ).x i) (k + 1))
              (broydenStep (fun i ↦ (run ψ).x i) (k + 1)) := by
  let A := run ψ
  let H := A.matrix k
  let s := broydenStep (E := Point) A k
  let y := broydenSecant (E := Point) A.g k
  let g := A.g (k + 1)
  let v := broydenClassDirection H s y
  have hGeneratedPrev : A.GeneratedThrough (k + 1) :=
    generatedThrough_of_le hGenerated (Nat.le_succ (k + 1))
  have hNotStopped : A.ε < ‖A.g k‖ := hGenerated k (Nat.lt_succ_of_lt (Nat.lt_succ_self k))
  have hNotStoppedNext : A.ε < ‖A.g (k + 1)‖ := hGenerated (k + 1) (Nat.lt_succ_self (k + 1))
  have hAlphaPos : 0 < A.α (k + 1) := (A.stepSpec hNotStoppedNext).2.1
  have hsy : dotProduct s y ≠ 0 := by
    simpa [A, s, y, dotProduct, innerEuclidean_eq_dot] using!
      GeneralQuasiNewtonMethod.IsBroydenClassRun.secant_inner_ne_zero (hRun ψ) k hNotStopped
  have hy : y ≠ 0 := right_ne_zero_of_dotProduct_ne_zero hsy
  have hyLp : y.ofLp ≠ 0 := by
    simpa using hy
  have hyHyPos : 0 < dotProduct y (H.mulVec y) := by
    -- Positive definiteness supplies the normalization factor in the correction direction.
    simpa [A, H, y] using hMatrixPosDef.dotProduct_mulVec_pos hyLp
  have hStageMatrix :
      A.matrix (k + 1) =
        broydenClassBfgsMatrix A k + (params ψ k - 1) • Matrix.vecMulVec v v := by
    -- Normalize the current stage matrix once to the `BFGS + rank-one correction` form.
    simpa [A, H, s, y, v] using
      stageMatrix_eq_bfgsPlusCorrection
        hInitialMatrix hRun hMatrix0PosDef hGeneratedPrev hMatrixPosDef
  obtain ⟨c, hc, hd⟩ :=
    nextDirection_eq_pos_smul_bfgsSearch
      hInitialMatrix hRun hParameterLower hMatrix0PosDef hGenerated hMatrixPosDef
  have hSeed :
      -(broydenClassBfgsMatrix A k).toEuclideanLin g =
        Real.sqrt (dotProduct y (H.mulVec y)) • v := by
    -- Freeze the common auxiliary BFGS search seed in the correction-direction spelling.
    simpa [A, H, s, y, g, v] using
      bfgsSearchDirection_eq_smul_correctionVector
        hInitialMatrix hRun hMatrix0PosDef hGenerated hMatrixPosDef
  let t : ℝ := A.α (k + 1) * c * Real.sqrt (dotProduct y (H.mulVec y))
  have htPos : 0 < t := by
    exact mul_pos (mul_pos hAlphaPos hc) (Real.sqrt_pos.2 hyHyPos)
  have hStep :
      broydenStep (E := Point) A (k + 1) = t • v := by
    have hRealized :
        broydenStep (E := Point) A (k + 1) = A.α (k + 1) • A.d (k + 1) := by
      have hUpdate : A (k + 2) = A (k + 1) + A.α (k + 1) • A.d (k + 1) :=
        (A.stepSpec hNotStoppedNext).2.2.1
      calc
        broydenStep (E := Point) A (k + 1) = A (k + 2) - A (k + 1) := by rfl
        _ = (A (k + 1) + A.α (k + 1) • A.d (k + 1)) - A (k + 1) := by rw [hUpdate]
        _ = A.α (k + 1) • A.d (k + 1) := by abel
    -- Rewrite the realized next step through the common auxiliary BFGS seed and collect the
    -- positive scalar into the single coefficient `t`.
    calc
      broydenStep (E := Point) A (k + 1) = A.α (k + 1) • A.d (k + 1) := hRealized
      _ = A.α (k + 1) • (c • (-(broydenClassBfgsMatrix A k).toEuclideanLin g)) := by rw [hd]
      _ = A.α (k + 1) • (c • (Real.sqrt (dotProduct y (H.mulVec y)) • v)) := by rw [hSeed]
      _ = t • v := by
            simp [t, smul_smul, mul_assoc, mul_left_comm, mul_comm]
  have hOuter :
      Matrix.vecMulVec (broydenStep (E := Point) A (k + 1)) (broydenStep (E := Point) A (k + 1)) =
        (t ^ (2 : ℕ)) • Matrix.vecMulVec v v := by
    -- The realized-step outer product is the correction-direction outer product scaled by `t²`.
    rw [hStep, WithLp.ofLp_smul, Matrix.smul_vecMulVec, Matrix.vecMulVec_smul]
    simp [pow_two, smul_smul, mul_assoc, mul_left_comm, mul_comm]
  have ht2_ne : t ^ (2 : ℕ) ≠ 0 := by
    exact pow_ne_zero 2 htPos.ne'
  have hOuter' :
      Matrix.vecMulVec v v =
        (t ^ (2 : ℕ))⁻¹ •
          Matrix.vecMulVec (broydenStep (E := Point) A (k + 1)) (broydenStep (E := Point) A (k + 1)) := by
    calc
      Matrix.vecMulVec v v
          = (t ^ (2 : ℕ))⁻¹ • ((t ^ (2 : ℕ)) • Matrix.vecMulVec v v) := by
              simp [smul_smul, ht2_ne]
      _ = (t ^ (2 : ℕ))⁻¹ •
            Matrix.vecMulVec (broydenStep (E := Point) A (k + 1)) (broydenStep (E := Point) A (k + 1)) := by
              rw [hOuter]
  refine ⟨(params ψ k - 1) * (t ^ (2 : ℕ))⁻¹, ?_⟩
  -- Rewrite the stage matrix through the realized-step outer product and absorb all scalars into
  -- one coefficient.
  calc
    A.matrix (k + 1) = broydenClassBfgsMatrix A k + (params ψ k - 1) • Matrix.vecMulVec v v :=
      hStageMatrix
    _ = broydenClassBfgsMatrix A k
          + (params ψ k - 1) •
              ((t ^ (2 : ℕ))⁻¹ •
                Matrix.vecMulVec (broydenStep (E := Point) A (k + 1)) (broydenStep (E := Point) A (k + 1))) := by
            rw [hOuter']
    _ = broydenClassBfgsMatrix A k
          + ((params ψ k - 1) * (t ^ (2 : ℕ))⁻¹) •
              Matrix.vecMulVec (broydenStep (E := Point) A (k + 1)) (broydenStep (E := Point) A (k + 1)) := by
            simp [smul_smul, mul_assoc]


/-- Two admissible runs agree at the next iterate and the BFGS update.
The index type may be a pair. We never need to run the method at hybrid
or inadmissible parameter sequences, or require equal parameter tails. -/
theorem independent_pair
    (hInitialIterate : ∀ ψ : I, (run ψ).x 0 = x0)
    (hInitialMatrix : ∀ ψ : I, (run ψ).matrix 0 = H0)
    (hSelect :
      ∀ (ψ : I) (j : ℕ), (run ψ).ε < ‖(run ψ).g j‖ →
        (run ψ).α j = select j ((run ψ).x j) ((run ψ).d j))
    (hSelect_ray :
      ∀ (j : ℕ) (x d : Point) (c : ℝ), 0 < c →
        select j x (c • d) • (c • d) = select j x d • d)
    (hRun : ∀ ψ : I, IsBroydenClassRun (run ψ) (params ψ))
    (hParameterLower : ∀ ψ, Admissible (run ψ) (params ψ))
    (hMatrix0PosDef : H0.PosDef)
    (k : ℕ)
    (hGenerated : (run φ).GeneratedThrough (k + 1))
    (hGenerated' : (run φ').GeneratedThrough (k + 1)) :
    (run φ).x (k + 1) = (run φ').x (k + 1) ∧
      broydenClassBfgsMatrix (run φ) k = broydenClassBfgsMatrix (run φ') k := by
  induction k with
  | zero =>
    let k : ℕ := 0
    have hxk : (run φ).x k = (run φ').x k :=
      (hInitialIterate _).trans (hInitialIterate _).symm
    have hMatrixk : (run φ).matrix k = (run φ').matrix k :=
      (hInitialMatrix _).trans (hInitialMatrix _).symm
    have hNotStoppedφ := hGenerated k (Nat.zero_lt_succ _)
    have hNotStoppedψ := hGenerated' k (Nat.zero_lt_succ _)
    have hGradientk := gradient_eq_of_iterate_eq hxk
    have hDirectionk : (run φ).d k = (run φ').d k := by
      rw [(run φ).direction_eq_matrix hNotStoppedφ, (run φ').direction_eq_matrix hNotStoppedψ]
      simp [hMatrixk, hGradientk]
    have hAlphak : (run φ).α k = (run φ').α k := by
      rw [hSelect φ k hNotStoppedφ, hSelect φ' k hNotStoppedψ, hxk, hDirectionk]
    have hXsucc : (run φ).x (k + 1) = (run φ').x (k + 1) := by
      -- The stage-`k` step is still determined entirely by the frozen frontier.
      calc
        (run φ).x (k + 1) = (run φ).x k + (run φ).α k • (run φ).d k := by
          simpa using ((run φ).stepSpec hNotStoppedφ).2.2.1
        _ = (run φ').x k + (run φ').α k • (run φ').d k := by rw [hxk, hAlphak, hDirectionk]
        _ = (run φ').x (k + 1) := by
          simpa using ((run φ').stepSpec hNotStoppedψ).2.2.1.symm
    have hStepk : broydenStep (E := Point) (run φ) k = broydenStep (E := Point) (run φ') k := by
      simp [broydenStep, hxk, hXsucc]
    have hSecantk : broydenSecant (run φ).g k = broydenSecant (E := Point) (run φ').g k := by
      exact secant_eq_of_consecutiveIterate_eq hxk hXsucc
    have hBfgs :
        broydenClassBfgsMatrix (run φ) k = broydenClassBfgsMatrix (run φ') k := by
      -- The auxiliary BFGS seed at stage `k` uses only the already frozen frontier data.
      calc
        broydenClassBfgsMatrix (run φ) k
            = bfgsInverseUpdate
                ((run φ).matrix k)
                (broydenStep (E := Point) (run φ) k)
                (broydenSecant (run φ).g k) := rfl
        _ = bfgsInverseUpdate
                ((run φ').matrix k)
                (broydenStep (E := Point) (run φ') k)
                (broydenSecant (E := Point) (run φ').g k) := by rw [hMatrixk, hStepk, hSecantk]
        _ = broydenClassBfgsMatrix (run φ') k := rfl
    exact ⟨hXsucc,hBfgs⟩
  | succ k ih =>
    have hGeneratedPrefixφ : (run φ).GeneratedThrough (k + 1) :=
      generatedThrough_of_le hGenerated (Nat.le_succ (k + 1))
    have hGeneratedPrefixφ' : (run φ').GeneratedThrough (k + 1) :=
      generatedThrough_of_le hGenerated' (Nat.le_succ (k + 1))
    obtain ⟨hxFrontierφφ',hBfgsFrontierφφ'⟩ := ih hGeneratedPrefixφ hGeneratedPrefixφ'
    have hMatrixPosDefφ : ((run φ).matrix k).PosDef :=
      matrixPosDef_of_generatedPrefix hInitialMatrix hRun hParameterLower hMatrix0PosDef
        hGeneratedPrefixφ
    have hMatrixPosDefφ' : ((run φ').matrix k).PosDef :=
      matrixPosDef_of_generatedPrefix hInitialMatrix hRun hParameterLower hMatrix0PosDef
        hGeneratedPrefixφ'
    have hNotStoppedNextφ : (run φ).ε < ‖(run φ).g (k + 1)‖ :=
      hGenerated (k + 1) (Nat.lt_succ_self (k + 1))
    have hGradientFrontier : (run φ).g (k + 1) = (run φ').g (k + 1) :=
      gradient_eq_of_iterate_eq hxFrontierφφ'
    let q : Point := -(broydenClassBfgsMatrix (run φ) k).toEuclideanLin ((run φ).g (k + 1))
    have hStepφ :
        broydenStep (E := Point) (run φ) (k + 1) = select (k + 1) ((run φ).x (k + 1)) q • q := by
      -- Package the current-parameter dependence into the common frozen auxiliary BFGS seed.
      simpa [q] using
        broydenStep_succ_eq_selectedSeed
          hSelect hSelect_ray hInitialMatrix hRun hParameterLower hMatrix0PosDef
          hGenerated hMatrixPosDefφ
    have hStepφ' :
        broydenStep (E := Point) (run φ') (k + 1) = select (k + 1) ((run φ).x (k + 1)) q • q := by
      -- The same selector-applied displacement appears for `φ'` because the stage-`k + 1`
      -- frontier and auxiliary BFGS seed already agree.
      simpa [q, hxFrontierφφ', hBfgsFrontierφφ', hGradientFrontier] using
        broydenStep_succ_eq_selectedSeed
          hSelect hSelect_ray hInitialMatrix hRun hParameterLower hMatrix0PosDef
          hGenerated' hMatrixPosDefφ'
    have hStepSucc :
        broydenStep (E := Point) (run φ) (k + 1) = broydenStep (E := Point) (run φ') (k + 1) :=
      hStepφ.trans hStepφ'.symm
    have hxSucc : (run φ).x (k + 2) = (run φ').x (k + 2) := by
      -- Equal stage-`k + 1` frontiers and equal realized next steps force equal next iterates.
      calc
        (run φ).x (k + 2) = (run φ).x (k + 1) + broydenStep (E := Point) (run φ) (k + 1) := by
          simp [broydenStep, sub_eq_add_neg]
        _ = (run φ').x (k + 1) + broydenStep (E := Point) (run φ') (k + 1) := by
              rw [hxFrontierφφ', hStepSucc]
        _ = (run φ').x (k + 2) := by
              simp [broydenStep, sub_eq_add_neg]
    have hGradientSucc : (run φ).g (k + 2) = (run φ').g (k + 2) :=
      gradient_eq_of_iterate_eq hxSucc
    have hSecantSucc :
        broydenSecant (run φ).g (k + 1) = broydenSecant (run φ').g (k + 1) := by
      -- The common stage-`k + 1` and stage-`k + 2` iterates give a common next secant.
      exact secant_eq_of_consecutiveIterate_eq hxFrontierφφ' hxSucc
    have hStageMatrixDataφ :
        ∃ a : ℝ,
          (run φ).matrix (k + 1) =
            broydenClassBfgsMatrix (run φ) k +
              a • Matrix.vecMulVec (broydenStep (E := Point) (run φ) (k + 1)) (broydenStep (E := Point) (run φ) (k + 1)) := by
      simpa using
        stageMatrix_eq_bfgsPlusNextStepOuter
          hInitialMatrix hRun hParameterLower hMatrix0PosDef hGenerated hMatrixPosDefφ
    rcases hStageMatrixDataφ with ⟨aφ, hStageMatrixφ⟩
    have hStageMatrixDataφ' :
        ∃ a : ℝ,
          (run φ').matrix (k + 1) =
            broydenClassBfgsMatrix (run φ') k +
              a • Matrix.vecMulVec (broydenStep (E := Point) (run φ') (k + 1)) (broydenStep (E := Point) (run φ') (k + 1)) := by
      simpa using
        stageMatrix_eq_bfgsPlusNextStepOuter
          hInitialMatrix hRun hParameterLower hMatrix0PosDef hGenerated' hMatrixPosDefφ'
    rcases hStageMatrixDataφ' with ⟨aφ', hStageMatrixφ'⟩
    have hsySucc :
        dotProduct (broydenStep (E := EuclideanSpace ℝ (Fin n)) (run φ) (k + 1))
          (broydenSecant (E := EuclideanSpace ℝ (Fin n)) (run φ).g (k + 1)) ≠ 0 :=
      by
        simpa only [innerEuclidean_eq_dot] using!
          GeneralQuasiNewtonMethod.IsBroydenClassRun.secant_inner_ne_zero
            (hRun φ) (k + 1) hNotStoppedNextφ
    have hBfgsSucc :
        broydenClassBfgsMatrix (run φ) (k + 1) =
          broydenClassBfgsMatrix (run φ') (k + 1) := by
      -- Rewrite both stage-`k + 1` matrices as the common auxiliary BFGS seed plus a rank-one
      -- term along the common realized step, then discard that term through the BFGS projector.
      calc
        broydenClassBfgsMatrix (run φ) (k + 1)
            = bfgsInverseUpdate
                ((run φ).matrix (k + 1))
                (broydenStep (E := Point) (run φ) (k + 1))
                (broydenSecant (run φ).g (k + 1)) := rfl
        _ = bfgsInverseUpdate
                (broydenClassBfgsMatrix (run φ) k)
                (broydenStep (E := Point) (run φ) (k + 1))
                (broydenSecant (run φ).g (k + 1)) := by
              rw [hStageMatrixφ]
              simpa using
                bfgsInverseUpdate_eq_of_rankOneAlongStep
                  (broydenClassBfgsMatrix (run φ) k)
                  (broydenStep (E := Point) (run φ) (k + 1))
                  (broydenSecant (run φ).g (k + 1))
                  aφ
                  hsySucc
        _ = bfgsInverseUpdate
                (broydenClassBfgsMatrix (run φ') k)
                (broydenStep (E := Point) (run φ') (k + 1))
                (broydenSecant (run φ').g (k + 1)) := by
              rw [hBfgsFrontierφφ', hStepSucc, hSecantSucc]
        _ = bfgsInverseUpdate
                ((run φ').matrix (k + 1))
                (broydenStep (E := Point) (run φ') (k + 1))
                (broydenSecant (run φ').g (k + 1)) := by
              rw [hStageMatrixφ']
              simpa using
                (bfgsInverseUpdate_eq_of_rankOneAlongStep
                  (broydenClassBfgsMatrix (run φ') k)
                  (broydenStep (E := Point) (run φ') (k + 1))
                  (broydenSecant (run φ').g (k + 1))
                  aφ'
                  (by simpa [hStepSucc, hSecantSucc] using hsySucc)).symm
        _ = broydenClassBfgsMatrix (run φ') (k + 1) := rfl
    exact ⟨hxSucc, hBfgsSucc⟩

end

section


/-- Sun–Yuan Theorem 5.2.4, iterate independence for two admissible runs with
a common selector of exact minimizers on each ray. -/
theorem broydenClassIterate_independent_of_parameters
    {f : Point → ℝ}
    {I : Type} {params : I → ℕ → ℝ} {run : I → GeneralQuasiNewtonMethod f}
    {φ φ' : I}
    {x0 : EuclideanSpace ℝ (Fin n)}
    {H0 : Matrix (Fin n) (Fin n) ℝ}
    {select : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hInitialIterate : ∀ ψ : I, (run ψ).x 0 = x0)
    (hInitialMatrix : ∀ ψ : I, (run ψ).matrix 0 = H0)
    (hSelect :
      ∀ (ψ : I) (j : ℕ), (run ψ).ε < ‖(run ψ).g j‖ →
        (run ψ).α j = select j ((run ψ).x j) ((run ψ).d j))
    (hSelect_ray :
      ∀ (j : ℕ) (x d : EuclideanSpace ℝ (Fin n)) (c : ℝ), 0 < c →
        select j x (c • d) • (c • d) = select j x d • d)
    (hRun : ∀ ψ : I, IsBroydenClassRun (run ψ) (params ψ))
    (hParameterLower : ∀ ψ, Admissible (run ψ) (params ψ))
    (hMatrix0PosDef : H0.PosDef)
    (k : ℕ)
    (hGenerated : (run φ).GeneratedThrough (k + 1))
    (hGenerated' : (run φ').GeneratedThrough (k + 1)) :
    (run φ).x (k + 1) = (run φ').x (k + 1) :=
  -- This public conclusion is the iterate projection of the shared pair theorem.
  (independent_pair
    hInitialIterate hInitialMatrix hSelect hSelect_ray hRun hParameterLower
    hMatrix0PosDef k hGenerated hGenerated').1

/-- Sun–Yuan Theorem 5.2.4, independence of the auxiliary BFGS update. -/
theorem broydenClassBfgsMatrix_independent_of_parameters
    {f : Point → ℝ}
    {I : Type} {params : I → ℕ → ℝ} {run : I → GeneralQuasiNewtonMethod f}
    {φ φ' : I}
    {x0 : EuclideanSpace ℝ (Fin n)}
    {H0 : Matrix (Fin n) (Fin n) ℝ}
    {select : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hInitialIterate : ∀ ψ : I, (run ψ).x 0 = x0)
    (hInitialMatrix : ∀ ψ : I, (run ψ).matrix 0 = H0)
    (hSelect :
      ∀ (ψ : I) (j : ℕ), (run ψ).ε < ‖(run ψ).g j‖ →
        (run ψ).α j = select j ((run ψ).x j) ((run ψ).d j))
    (hSelect_ray :
      ∀ (j : ℕ) (x d : EuclideanSpace ℝ (Fin n)) (c : ℝ), 0 < c →
        select j x (c • d) • (c • d) = select j x d • d)
    (hRun : ∀ ψ : I, IsBroydenClassRun (run ψ) (params ψ))
    (hParameterLower : ∀ ψ, Admissible (run ψ) (params ψ))
    (hMatrix0PosDef : H0.PosDef)
    (k : ℕ)
    (hGenerated : (run φ).GeneratedThrough (k + 1))
    (hGenerated' : (run φ').GeneratedThrough (k + 1)) :
    broydenClassBfgsMatrix (run φ) k = broydenClassBfgsMatrix (run φ') k :=
  (independent_pair
    hInitialIterate hInitialMatrix hSelect hSelect_ray hRun hParameterLower
    hMatrix0PosDef k hGenerated hGenerated').2

end

end BroydenClassParameterIndependence
