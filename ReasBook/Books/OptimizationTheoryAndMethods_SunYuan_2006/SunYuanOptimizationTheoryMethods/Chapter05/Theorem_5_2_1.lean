/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter05.Algorithm_5_1_1
import SunYuanOptimizationTheoryMethods.Chapter04.Theorem_4_1_3
import SunYuanOptimizationTheoryMethods.Chapter05.Definition_5_2_extra_1

noncomputable section

section

variable {n : ℕ}

-- Local declaration justification (source-local notation): the source formulas in this item are
-- written repeatedly on the fixed Euclidean space `ℝ^n`, and this file keeps that notation local
-- rather than introducing a reusable owner-level alias.
local notation "Point" => EuclideanSpace ℝ (Fin n)
-- Local declaration justification (source-local notation): the source formulas in this item are
-- stated on one fixed real `n × n` matrix space, and the alias is used only to keep those local
-- source-facing statements readable.
local notation "MatrixN" => Matrix (Fin n) (Fin n) ℝ

-- Domain sampling for this file:
-- * primary domain: exact-line-search Broyden-class quasi-Newton runs on Euclidean quadratic
--   objectives;
-- * sampled project owners in the minimal closure:
--   `GeneralQuasiNewtonMethod`,
--   `GeneralQuasiNewtonMethod.HasExactLineSearchOnNonnegativeRay`,
--   `quadraticObjective`,
--   `broydenStep` / `broydenSecant`,
--   `broydenClassInverseUpdate`;
-- * core/canonical owner reused for exact line search: `A.HasExactLineSearchOnNonnegativeRay`;
-- * source-facing owner for the Broyden update data:
--   `GeneralQuasiNewtonMethod.GeneralQuasiNewtonMethod.IsBroydenClassRun`;
-- * source-facing specialization for Theorem 5.2.1:
--   `GeneralQuasiNewtonMethod.GeneralQuasiNewtonMethod.IsBroydenClassMethod`;
-- * primitive data: a quasi-Newton run together with the symmetric stagewise inverse-Hessian
--   approximations, a positive-definite initial inverse-Hessian approximation, the secant
--   denominators, and the Broyden inverse-update data at each nonterminal stage, reusing the
--   upstream exact-line-search owner;
-- * derived API: `GeneralQuasiNewtonMethod.GeneratedThrough`, the stagewise `stepSpec`, and the
--   five quadratic-termination theorems below.

namespace GeneralQuasiNewtonMethod

section BroydenClassRun

variable {f : (EuclideanSpace ℝ (Fin n)) → ℝ}

/-- An exact-line-search Broyden-class run for `f` is a general quasi-Newton run with zero
stopping tolerance, the ordinary secant denominators, and the explicit inverse-Hessian
Broyden-class update on the Euclidean matrix model `A.matrix`, reusing the Chapter 5 exact-line-
search owner `A.HasExactLineSearchOnNonnegativeRay`. The source-faithful symmetric
variable-metric specialization used in Theorem 5.2.1 is recorded separately by
`IsBroydenClassMethod`. -/
structure IsBroydenClassRun
    {f : Point → ℝ} (A : GeneralQuasiNewtonMethod f) (φ : ℕ → ℝ) : Prop where
  toHasExactLineSearchOnNonnegativeRay : A.HasExactLineSearchOnNonnegativeRay
  epsilon_eq_zero : A.ε = 0
  secant_dot_ne_zero (k : ℕ) (_ : A.ε < ‖A.g k‖) :
    dotProduct (A (k + 1) - A k) (A.g (k + 1) - A.g k) ≠ 0
  curvature_dot_ne_zero (k : ℕ) (_ : A.ε < ‖A.g k‖) :
    dotProduct (A.g (k + 1) - A.g k) ((A.matrix k).mulVec (A.g (k + 1) - A.g k)) ≠ 0
  update_eq (k : ℕ) (_ : A.ε < ‖A.g k‖) :
    A.matrix (k + 1) =
      broydenClassInverseUpdate
        (A.matrix k) (A (k + 1) - A k) (A.g (k + 1) - A.g k) (φ k)

namespace IsBroydenClassRun

/-- Unfolding `IsBroydenClassRun A φ` gives exact line search on the nonnegative ray, zero
stopping tolerance, and the stagewise denominator/update data for the inverse-form Broyden
family. -/
theorem iff
    {A : GeneralQuasiNewtonMethod f} {φ : ℕ → ℝ} :
    IsBroydenClassRun A φ ↔
      A.HasExactLineSearchOnNonnegativeRay ∧
        A.ε = 0 ∧
        (∀ k : ℕ, ∀ _ : A.ε < ‖A.g k‖,
          dotProduct (broydenStep (E := Point) A k) (broydenSecant (E := Point) A.g k) ≠ 0) ∧
        (∀ k : ℕ, ∀ _ : A.ε < ‖A.g k‖,
          dotProduct (broydenSecant (E := Point) A.g k) ((A.matrix k).mulVec (broydenSecant (E := Point) A.g k)) ≠ 0) ∧
        (∀ k : ℕ, ∀ _ : A.ε < ‖A.g k‖,
          A.matrix (k + 1) =
            broydenClassInverseUpdate
              (A.matrix k) (broydenStep (E := Point) A k) (broydenSecant (E := Point) A.g k) (φ k)) :=
  ⟨fun hBroyden ↦
      ⟨hBroyden.toHasExactLineSearchOnNonnegativeRay, hBroyden.epsilon_eq_zero,
        hBroyden.secant_dot_ne_zero, hBroyden.curvature_dot_ne_zero, hBroyden.update_eq⟩,
    fun ⟨hLineSearch, hEpsilon, hSecant, hCurvature, hUpdate⟩ ↦
      ⟨hLineSearch, hEpsilon, hSecant, hCurvature, hUpdate⟩⟩

/-- Every nonterminal Broyden-class stage has exact line search, admissible secant denominators,
and the explicit inverse-Hessian Broyden update formula. -/
theorem stepSpec
    {A : GeneralQuasiNewtonMethod f} {φ : ℕ → ℝ}
    (hBroyden : IsBroydenClassRun A φ) {k : ℕ}
    (hk : A.ε < ‖A.g k‖) :
    IsMinOn (LineSearch.profile f (A k) (A.d k)) (Set.Ici 0) (A.α k) ∧
      dotProduct (broydenStep (E := Point) A k) (broydenSecant (E := Point) A.g k) ≠ 0 ∧
      dotProduct (broydenSecant (E := Point) A.g k) ((A.matrix k).mulVec (broydenSecant (E := Point) A.g k)) ≠ 0 ∧
      A.matrix (k + 1) =
        broydenClassInverseUpdate
          (A.matrix k) (broydenStep (E := Point) A k) (broydenSecant (E := Point) A.g k) (φ k) :=
  ⟨hBroyden.toHasExactLineSearchOnNonnegativeRay.isMinOn k, hBroyden.secant_dot_ne_zero k hk,
    hBroyden.curvature_dot_ne_zero k hk, hBroyden.update_eq k hk⟩

end IsBroydenClassRun

end BroydenClassRun

section BroydenClassMethod

variable {G : (Matrix (Fin n) (Fin n) ℝ)} {b : (EuclideanSpace ℝ (Fin n))} {c : ℝ}

local notation "f" => quadraticObjective G b c

/-- A Broyden-class method for the quadratic objective `quadraticObjective G b c` is an
exact-line-search Broyden-class run for that objective with a symmetric positive-definite
initial inverse-Hessian approximation and a positive-definite quadratic Hessian `G`.
The symmetric variable-metric hypothesis is kept explicit on `A.matrix0`, and the
generated-prefix symmetry is then recovered from the Broyden update formula below. This is the
source-facing symmetric variable-metric Broyden family, so arbitrary nonsymmetric initial inverse
matrices are excluded. Later-stage positive definiteness is handled separately by Chapter05
Theorem 5.2.2. -/
structure IsBroydenClassMethod
    {G : MatrixN} {b : Point} {c : ℝ}
    (A : GeneralQuasiNewtonMethod (quadraticObjective G b c)) (φ : ℕ → ℝ) : Prop
    extends IsBroydenClassRun A φ where
  matrix0_isSymm : A.matrix0.IsSymm
  matrix0_posDef : A.matrix0.PosDef
  posDef : G.PosDef

namespace IsBroydenClassMethod

/-- Along the generated part of a source-faithful Broyden-class method, every inverse-Hessian
approximation remains symmetric. This is the symmetric variable-metric invariant used in
Chapter 5.2. -/
theorem matrix_isSymm
    {A : GeneralQuasiNewtonMethod f} {φ : ℕ → ℝ}
    (hBroyden : IsBroydenClassMethod A φ) {k : ℕ}
    (hGenerated : A.GeneratedThrough k) :
    (A.matrix k).IsSymm := by
  induction k with
  | zero =>
      change A.matrix0.IsSymm
      exact hBroyden.matrix0_isSymm
  | succ j ih =>
      have hGeneratedPrev : A.GeneratedThrough j := by
        intro i hi
        exact hGenerated i (Nat.lt_trans hi (Nat.lt_succ_self j))
      have hNotStopped : A.ε < ‖A.g j‖ := hGenerated j (Nat.lt_succ_self j)
      have hMatrixSymm : (A.matrix j).IsSymm := ih hGeneratedPrev
      simpa [hBroyden.toIsBroydenClassRun.update_eq j hNotStopped] using
        (broydenClassInverseUpdate_isSymm
          hMatrixSymm
          (broydenStep (E := Point) A j)
          (broydenSecant (E := Point) A.g j)
          (φ j))

/-- Along any generated source-faithful Broyden-class prefix, the next inverse-Hessian
approximation is symmetric. -/
theorem next_matrix_isSymm
    {A : GeneralQuasiNewtonMethod f} {φ : ℕ → ℝ}
    (hBroyden : IsBroydenClassMethod A φ) {k : ℕ}
    (hGenerated : A.GeneratedThrough (k + 1)) :
    (A.matrix (k + 1)).IsSymm :=
  hBroyden.matrix_isSymm hGenerated

/-- Expanding `IsBroydenClassMethod A φ` recovers the exact-line-search Broyden-class run data
together with the source-faithful initial symmetry, initial positive-definiteness, and
positive-definite Hessian hypotheses. -/
theorem spec
    {A : GeneralQuasiNewtonMethod f} {φ : ℕ → ℝ}
    (hBroyden : IsBroydenClassMethod A φ) :
    IsBroydenClassRun A φ ∧ A.matrix0.IsSymm ∧ A.matrix0.PosDef ∧ G.PosDef :=
  ⟨hBroyden.toIsBroydenClassRun, hBroyden.matrix0_isSymm, hBroyden.matrix0_posDef,
    hBroyden.posDef⟩

end IsBroydenClassMethod

/-- Helper for Theorem 5 2 1: shortening a generated Broyden prefix preserves generatedness. -/
theorem generatedThrough_of_le
    {A : GeneralQuasiNewtonMethod f} {m k : ℕ}
    (hGenerated : A.GeneratedThrough m) (hkm : k ≤ m) :
    A.GeneratedThrough k := by
  -- Restrict the nonterminal witness to the shorter prefix.
  intro i hi
  exact hGenerated i (Nat.lt_of_lt_of_le hi hkm)

/-- Helper for Theorem 5 2 1: a witness in `EuclideanSpace ℝ ι` records the ambient finite
dimension `Fintype.card ι`. -/
abbrev ambientPointDim {ι : Type*} [Fintype ι] (_ : EuclideanSpace ℝ ι) : ℕ :=
  Fintype.card ι

/-- Helper for Theorem 5 2 1: pairing a matrix action against a second vector moves the matrix
to the transpose side of the Euclidean dot product. -/
theorem dotProduct_toEuclideanLin_eq_transpose
    (A : MatrixN) (u v : Point) :
    dotProduct (Matrix.toEuclideanLin A u) v =
      dotProduct u (Matrix.toEuclideanLin A.transpose v) := by
  -- Rewrite the Euclidean pairings to the matrix `dotProduct` identity with `Aᵀ`.
  simpa [Matrix.toEuclideanLin, Matrix.toLpLin_apply, dotProduct_comm] using
    (Matrix.dotProduct_transpose_mulVec (A := A) (x := u.ofLp) (y := v.ofLp)).symm

/-- Helper for Theorem 5 2 1: a symmetric matrix acts symmetrically inside the Euclidean dot
product. -/
theorem dotProduct_toEuclideanLin_of_isSymm
    {A : MatrixN} (hA : A.IsSymm) (u v : Point) :
    dotProduct (Matrix.toEuclideanLin A u) v =
      dotProduct u (Matrix.toEuclideanLin A v) := by
  -- Rewrite the transpose action away once and stay at the matrix-action layer.
  simpa [hA.eq] using dotProduct_toEuclideanLin_eq_transpose A u v

/-- Helper for Theorem 5 2 1: along the quadratic objective, each secant vector is the Hessian
action on the corresponding realized Broyden step. -/
theorem quadraticSecant_eq_hessianStep
    (A : GeneralQuasiNewtonMethod f) (φ : ℕ → ℝ)
    (hBroyden : IsBroydenClassMethod A φ) (k : ℕ) :
    broydenSecant (E := Point) A.g k = Matrix.toEuclideanLin G (broydenStep (E := Point) A k) := by
  have hGsymm : G.IsSymm := posDef_isSymm hBroyden.posDef
  have hgk1 : A.g (k + 1) = Matrix.toEuclideanLin G (A (k + 1)) + b := by
    -- Identify the recorded gradient at stage `k + 1` with the quadratic gradient formula.
    calc
      A.g (k + 1) = gradient (quadraticObjective G b c) (A (k + 1)) := by
        symm
        exact A.gradient_eq (k + 1)
      _ = Matrix.toEuclideanLin G (A (k + 1)) + b := by
        simpa using gradient_quadraticObjective G b c hGsymm (A (k + 1))
  have hgk : A.g k = Matrix.toEuclideanLin G (A k) + b := by
    -- The same quadratic gradient identification holds at stage `k`.
    calc
      A.g k = gradient (quadraticObjective G b c) (A k) := by
        symm
        exact A.gradient_eq k
      _ = Matrix.toEuclideanLin G (A k) + b := by
        simpa using gradient_quadraticObjective G b c hGsymm (A k)
  -- Subtract the two explicit quadratic gradients.
  calc
    broydenSecant (E := Point) A.g k
        = (Matrix.toEuclideanLin G (A (k + 1)) + b) - (Matrix.toEuclideanLin G (A k) + b) := by
            rw [broydenSecant, hgk1, hgk]
    _ = Matrix.toEuclideanLin G (broydenStep (E := Point) A k) := by
          simp [broydenStep]

/-- Helper for Theorem 5 2 1: on a nonterminal quadratic Broyden stage, the realized step cannot
vanish, because the secant denominator would then collapse. -/
theorem step_ne_zero
    (A : GeneralQuasiNewtonMethod f) (φ : ℕ → ℝ)
    (hBroyden : IsBroydenClassMethod A φ)
    {k : ℕ} (hk : A.ε < ‖A.g k‖) :
    broydenStep (E := Point) A k ≠ 0 := by
  intro hs
  have hsy :
      dotProduct (broydenStep (E := Point) A k) (broydenSecant (E := Point) A.g k) ≠ 0 :=
    hBroyden.toIsBroydenClassRun.secant_dot_ne_zero k hk
  have hy : broydenSecant (E := Point) A.g k = 0 := by
    simpa [hs] using quadraticSecant_eq_hessianStep (A := A) φ hBroyden k
  exact hsy <| by simp [broydenStep, broydenSecant, hs, hy]

/-- Helper for Theorem 5 2 1: exact line search along the recorded Broyden direction
reparameterizes to exact line search along the realized displacement with step length `1`. -/
theorem exactLineSearch_onRealizedStep
    (A : GeneralQuasiNewtonMethod f) (φ : ℕ → ℝ)
    (hBroyden : IsBroydenClassMethod A φ) (k : ℕ) :
    IsExactLineSearchStepOnNonnegativeRay
      (quadraticObjective G b c) (A k) (broydenStep (E := Point) A k) 1 := by
  by_cases hTerm : A.terminatedAt k
  · rw [isExactLineSearchStepOnNonnegativeRay_iff]
    constructor
    · norm_num
    -- After termination the iterate is frozen, so the realized-step profile is constant.
    intro α hα
    have hx : A (k + 1) = A k := A.x_eq_succ_of_terminatedAt hTerm
    simp [broydenStep, hx, LineSearch.profile_apply]
  · have hk : A.ε < ‖A.g k‖ := lt_of_not_ge hTerm
    have hα_pos : 0 < A.α k := (A.stepSpec hk).2.1
    have hStep : broydenStep (E := Point) A k = A.α k • A.d k := by
      have hUpdate : A (k + 1) = A k + A.α k • A.d k := (A.stepSpec hk).2.2.1
      -- Rewrite the realized displacement through the recorded iterate update.
      calc
        broydenStep (E := Point) A k = (A k + A.α k • A.d k) - A k := by rw [broydenStep, hUpdate]
        _ = A.α k • A.d k := by
              abel
    rw [isExactLineSearchStepOnNonnegativeRay_iff]
    constructor
    · norm_num
    -- Reparameterize the original line-search ray by the positive scalar `A.α k`.
    intro α hα
    have hOpt :
        LineSearch.profile (quadraticObjective G b c) (A k) (A.d k) (A.α k) ≤
          LineSearch.profile (quadraticObjective G b c) (A k) (A.d k) (A.α k * α) := by
      exact
        (isMinOn_iff.mp
          (hBroyden.toIsBroydenClassRun.toHasExactLineSearchOnNonnegativeRay.isMinOn k))
          _
          (mul_nonneg hα_pos.le hα)
    simpa [hStep, broydenStep, LineSearch.profile_apply, one_smul, smul_smul, mul_assoc,
      mul_left_comm, mul_comm] using hOpt

/-- Helper for Theorem 5 2 1: exact line search on the realized Broyden step makes the next
gradient orthogonal to that displacement. -/
theorem exactLineSearch_nextGradient_orthogonalToStep
    (A : GeneralQuasiNewtonMethod f) (φ : ℕ → ℝ)
    (hBroyden : IsBroydenClassMethod A φ)
    {k : ℕ} (_hGenerated : A.GeneratedThrough (k + 1)) :
    dotProduct (A.g (k + 1)) (broydenStep (E := Point) A k) = 0 := by
  have hDerivZero :
      deriv (LineSearch.profile (quadraticObjective G b c) (A k) (broydenStep (E := Point) A k)) 1 = 0 := by
    have hRealized :
        IsExactLineSearchStepOnNonnegativeRay
          (quadraticObjective G b c) (A k) (broydenStep (E := Point) A k) 1 :=
      exactLineSearch_onRealizedStep (A := A) φ hBroyden k
    have hLocal :
        IsLocalMin
          (LineSearch.profile (quadraticObjective G b c) (A k) (broydenStep (E := Point) A k)) 1 :=
      hRealized.isMinOn.isLocalMin (Ici_mem_nhds (by norm_num : (0 : ℝ) < 1))
    -- The realized step length `1` lies in the interior of the nonnegative ray.
    exact hLocal.deriv_eq_zero
  have hGradAt :
      HasGradientAt
        (quadraticObjective G b c)
        (A.g (k + 1))
        (A k + (1 : ℝ) • broydenStep (E := Point) A k) := by
    -- Rewrite the next iterate as the base point plus the realized displacement.
    simpa [broydenStep, one_smul, sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using
      A.hasGradientAt (k + 1)
  have hDeriv :
      deriv (LineSearch.profile (quadraticObjective G b c) (A k) (broydenStep (E := Point) A k)) 1 =
        dotProduct (A.g (k + 1)) (broydenStep (E := Point) A k) := by
    -- The line-search derivative is the gradient pairing with the realized displacement.
    simpa [PiLp.inner_apply, dotProduct, mul_comm] using
      hGradAt.deriv_lineSearchObjective_apply
        (x := A k) (d := broydenStep (E := Point) A k) (t := (1 : ℝ))
  rw [hDeriv] at hDerivZero
  exact hDerivZero

/-- Helper for Theorem 5 2 1: if a symmetric DFP inverse update has both cross terms vanishing
on `z`, then the rank-two correction acts trivially on `z`. -/
theorem dfpInverseUpdate_mulVec_of_crossOrthogonal
    (H : MatrixN) (hH : H.IsSymm)
    (s y z : Point)
    (hsz : dotProduct s z = 0)
    (hyHz : dotProduct y (H.mulVec z) = 0) :
    (dfpInverseUpdate H s y).mulVec z = H.mulVec z := by
  have hHy :
      dotProduct (H.mulVec y) z = dotProduct y (H.mulVec z) := by
    simpa [Matrix.toEuclideanLin, Matrix.toLpLin_apply] using
      dotProduct_toEuclideanLin_of_isSymm hH y z
  -- Expand the DFP update and kill each rank-one correction by the two orthogonality hypotheses.
  calc
    (dfpInverseUpdate H s y).mulVec z
        = H.mulVec z
            + ((dotProduct s y)⁻¹ • Matrix.vecMulVec s s).mulVec z
            - ((dotProduct y (H.mulVec y))⁻¹ •
                Matrix.vecMulVec (H.mulVec y) (H.mulVec y)).mulVec z := by
              simp [dfpInverseUpdate, sub_eq_add_neg, Matrix.add_mulVec, Matrix.neg_mulVec]
    _ = H.mulVec z + 0 - 0 := by
          simp [Matrix.smul_mulVec, Matrix.vecMulVec_mulVec, hsz, hyHz, hHy]
    _ = H.mulVec z := by
          abel

/-- Helper for Theorem 5 2 1: if a symmetric BFGS inverse update has both cross terms vanishing
on `z`, then the compact projector form fixes `z`. -/
theorem bfgsInverseUpdate_mulVec_of_crossOrthogonal
    (H : MatrixN) (_hH : H.IsSymm)
    (s y z : Point)
    (hsz : dotProduct s z = 0)
    (hyHz : dotProduct y (H.mulVec z) = 0) :
    (bfgsInverseUpdate H s y).mulVec z = H.mulVec z := by
  have hRightFix :
      (1 - (dotProduct s y)⁻¹ • Matrix.vecMulVec y s).mulVec z = z := by
    -- The right projector fixes `z` because the `sᵀ z` scalar vanishes.
    ext i
    simp [sub_eq_add_neg, Matrix.add_mulVec, Matrix.neg_mulVec, Matrix.one_mulVec,
      Matrix.smul_mulVec, Matrix.vecMulVec_mulVec, hsz]
  have hLeftCorrectionZero :
      (((dotProduct s y)⁻¹ • Matrix.vecMulVec s y) * H).mulVec z = 0 := by
    -- The left correction kills `z` because it evaluates to the scalar `yᵀ (H z)`.
    have hVecMulDotZero : Matrix.vecMul y.ofLp H ⬝ᵥ z.ofLp = 0 := by
      simpa [Matrix.dotProduct_mulVec] using hyHz
    have hCoreZero : (Matrix.vecMulVec s y * H).mulVec z = 0 := by
      rw [Matrix.vecMulVec_mul]
      ext i
      simp [Matrix.vecMulVec_mulVec, hVecMulDotZero]
    calc
      (((dotProduct s y)⁻¹ • Matrix.vecMulVec s y) * H).mulVec z
          = (dotProduct s y)⁻¹ • ((Matrix.vecMulVec s y * H).mulVec z) := by
              simp [Matrix.smul_mul, Matrix.smul_mulVec]
      _ = 0 := by
            rw [hCoreZero]
            simp
  -- Expand the compact BFGS update and apply the two projector cancellations.
  calc
    (bfgsInverseUpdate H s y).mulVec z
        = (((1 - (dotProduct s y)⁻¹ • Matrix.vecMulVec s y) * H *
              (1 - (dotProduct s y)⁻¹ • Matrix.vecMulVec y s)).mulVec z)
            + (((dotProduct s y)⁻¹ • Matrix.vecMulVec s s).mulVec z) := by
              simp [bfgsInverseUpdate, Matrix.add_mulVec]
    _ = (((1 - (dotProduct s y)⁻¹ • Matrix.vecMulVec s y) * H).mulVec
          ((1 - (dotProduct s y)⁻¹ • Matrix.vecMulVec y s).mulVec z))
          + (((dotProduct s y)⁻¹ • Matrix.vecMulVec s s).mulVec z) := by
            rw [Matrix.mulVec_mulVec]
    _ = (((1 - (dotProduct s y)⁻¹ • Matrix.vecMulVec s y) * H).mulVec z)
          + (((dotProduct s y)⁻¹ • Matrix.vecMulVec s s).mulVec z) := by
            rw [hRightFix]
    _ = (H.mulVec z - (((dotProduct s y)⁻¹ • Matrix.vecMulVec s y) * H).mulVec z)
          + (((dotProduct s y)⁻¹ • Matrix.vecMulVec s s).mulVec z) := by
            simp [sub_eq_add_neg, Matrix.add_mul, Matrix.neg_mul, Matrix.smul_mul,
              Matrix.add_mulVec, Matrix.neg_mulVec]
    _ = H.mulVec z - 0 + (((dotProduct s y)⁻¹ • Matrix.vecMulVec s s).mulVec z) := by
          rw [hLeftCorrectionZero]
    _ = H.mulVec z + 0 := by
          simp [Matrix.smul_mulVec, Matrix.vecMulVec_mulVec, hsz]
    _ = H.mulVec z := by
          simp

/-- Helper for Theorem 5 2 1: if both cross terms vanish on `z`, then the affine Broyden-class
inverse update preserves the current matrix action on `z`. -/
theorem broydenClassInverseUpdate_mulVec_of_crossOrthogonal
    (H : MatrixN) (hH : H.IsSymm)
    (s y z : Point) (φ : ℝ)
    (hsz : dotProduct s z = 0)
    (hyHz : dotProduct y (H.mulVec z) = 0) :
    (broydenClassInverseUpdate H s y φ).mulVec z = H.mulVec z := by
  -- Expand the affine Broyden combination and reuse the DFP and BFGS preservation lemmas.
  calc
    (broydenClassInverseUpdate H s y φ).mulVec z
        = (1 - φ) • (dfpInverseUpdate H s y).mulVec z
            + φ • (bfgsInverseUpdate H s y).mulVec z := by
              simp [broydenClassInverseUpdate, Matrix.add_mulVec, Matrix.smul_mulVec]
    _ = (1 - φ) • H.mulVec z + φ • H.mulVec z := by
          rw [dfpInverseUpdate_mulVec_of_crossOrthogonal H hH s y z hsz hyHz,
            bfgsInverseUpdate_mulVec_of_crossOrthogonal H hH s y z hsz hyHz]
    _ = H.mulVec z := by
          ext i
          simp
          ring

/-- Helper for Theorem 5 2 1: at every nonterminal stage, the realized Broyden step is the
accepted step size times the current inverse-matrix search direction. -/
theorem broydenStep_eq_negAlphaMatrixGradient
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
    broydenStep (E := Point) A k = A.α k • A.d k := by
      simpa [broydenStep] using hUpdate
    _ = A.α k • (-Matrix.toEuclideanLin (A.matrix k) (A.g k)) := by
          rw [hDir]
    _ = -(A.α k) • Matrix.toEuclideanLin (A.matrix k) (A.g k) := by
          simp [smul_neg]

/-- Helper for Theorem 5 2 1: once the current matrix is exact on an earlier secant and the
current gradient is orthogonal to the corresponding earlier step, the fresh realized Broyden step
is orthogonal to that earlier secant. -/
theorem nextStepDotOldSecant_eq_zero
    (A : GeneralQuasiNewtonMethod f)
    (φ : ℕ → ℝ)
    (hBroyden : IsBroydenClassMethod A φ)
    {i j : ℕ}
    (hGenerated : A.GeneratedThrough (i + 2))
    (_hj : j ≤ i)
    (hHer :
      (A.matrix (i + 1)).mulVec (broydenSecant (E := Point) A.g j) = broydenStep (E := Point) A j)
    (hOrth : dotProduct (A.g (i + 1)) (broydenStep (E := Point) A j) = 0) :
    dotProduct (broydenStep (E := Point) A (i + 1)) (broydenSecant (E := Point) A.g j) = 0 := by
  have hk : A.ε < ‖A.g (i + 1)‖ := hGenerated (i + 1) (Nat.lt_succ_self (i + 1))
  have hPrefixGen : A.GeneratedThrough (i + 1) :=
    generatedThrough_of_le hGenerated (Nat.le_succ (i + 1))
  have hHsymm : (A.matrix (i + 1)).IsSymm := hBroyden.matrix_isSymm hPrefixGen
  have hSmul :
      dotProduct (-(A.α (i + 1)) • Matrix.toEuclideanLin (A.matrix (i + 1)) (A.g (i + 1)))
        (broydenSecant (E := Point) A.g j)
        =
          -(A.α (i + 1)) *
            dotProduct (Matrix.toEuclideanLin (A.matrix (i + 1)) (A.g (i + 1)))
              (broydenSecant (E := Point) A.g j) := by
    simpa [dotProduct] using
      smul_dotProduct
        (-(A.α (i + 1)))
        ((Matrix.toEuclideanLin (A.matrix (i + 1)) (A.g (i + 1))).ofLp)
        ((broydenSecant (E := Point) A.g j).ofLp)
  have hSymmDot :
      dotProduct (Matrix.toEuclideanLin (A.matrix (i + 1)) (A.g (i + 1)))
        (broydenSecant (E := Point) A.g j)
        =
          dotProduct (A.g (i + 1))
            (Matrix.toEuclideanLin (A.matrix (i + 1)) (broydenSecant (E := Point) A.g j)) :=
    dotProduct_toEuclideanLin_of_isSymm hHsymm (A.g (i + 1)) (broydenSecant (E := Point) A.g j)
  -- Rewrite the fresh step through the current inverse-Hessian action and move that action onto
  -- the old secant, where the hereditary clause closes the calculation.
  calc
    dotProduct (broydenStep (E := Point) A (i + 1)) (broydenSecant (E := Point) A.g j)
        =
          dotProduct (-(A.α (i + 1)) • Matrix.toEuclideanLin (A.matrix (i + 1)) (A.g (i + 1)))
            (broydenSecant (E := Point) A.g j) := by
              rw [broydenStep_eq_negAlphaMatrixGradient (A := A) hk]
    _ =
        -(A.α (i + 1)) *
          dotProduct (Matrix.toEuclideanLin (A.matrix (i + 1)) (A.g (i + 1)))
            (broydenSecant (E := Point) A.g j) := by
              exact hSmul
    _ =
        -(A.α (i + 1)) *
          dotProduct (A.g (i + 1))
            (Matrix.toEuclideanLin (A.matrix (i + 1)) (broydenSecant (E := Point) A.g j)) := by
              rw [hSymmDot]
    _ = -(A.α (i + 1)) * dotProduct (A.g (i + 1)) (broydenStep (E := Point) A j) := by
          have heq : (Matrix.toEuclideanLin (A.matrix (i + 1))
              (broydenSecant (E := Point) A.g j)).ofLp =
              (broydenStep (E := Point) A j).ofLp := hHer
          rw [heq]
    _ = -(A.α (i + 1)) * 0 := by
          rw [hOrth]
    _ = 0 := by
          ring

/-- Helper for Theorem 5 2 1: once the fresh realized step is orthogonal to an earlier secant,
the corresponding fresh secant is orthogonal to that earlier step. -/
theorem nextSecantDotOldStep_eq_zero
    (A : GeneralQuasiNewtonMethod f)
    (φ : ℕ → ℝ)
    (hBroyden : IsBroydenClassMethod A φ)
    {i j : ℕ}
    (hCross :
      dotProduct (broydenStep (E := Point) A (i + 1)) (broydenSecant (E := Point) A.g j) = 0) :
    dotProduct (broydenSecant (E := Point) A.g (i + 1)) (broydenStep (E := Point) A j) = 0 := by
  have hGsymm : G.IsSymm := posDef_isSymm hBroyden.posDef
  -- Rewrite the fresh secant through the quadratic Hessian action and then swap `G` across the
  -- Euclidean pairing before returning to the old secant.
  calc
    dotProduct (broydenSecant (E := Point) A.g (i + 1)) (broydenStep (E := Point) A j)
        =
          dotProduct (Matrix.toEuclideanLin G (broydenStep (E := Point) A (i + 1))) (broydenStep (E := Point) A j) := by
            rw [quadraticSecant_eq_hessianStep (A := A) φ hBroyden (i + 1)]
    _ =
        dotProduct (broydenStep (E := Point) A (i + 1))
          (Matrix.toEuclideanLin G (broydenStep (E := Point) A j)) := by
            simpa [dotProduct, sub_eq_add_neg] using
              dotProduct_toEuclideanLin_of_isSymm
                hGsymm (broydenStep (E := Point) A (i + 1)) (broydenStep (E := Point) A j)
    _ = dotProduct (broydenStep (E := Point) A (i + 1)) (broydenSecant (E := Point) A.g j) := by
          rw [quadraticSecant_eq_hessianStep (A := A) φ hBroyden j]
    _ = 0 := hCross

/-- Helper for Theorem 5 2 1: every generated Broyden-class prefix yields a `G`-conjugate family
of nonzero steps indexed by that prefix length. -/
theorem currentPrefixHereditaryAndGradientOrthogonal
    (A : GeneralQuasiNewtonMethod f)
    (φ : ℕ → ℝ)
    (hBroyden : IsBroydenClassMethod A φ)
    {k : ℕ}
    (hGenerated : A.GeneratedThrough k) :
    (∀ j : Fin k, (A.matrix k).mulVec (broydenSecant (E := Point) A.g j) = broydenStep (E := Point) A j) ∧
      ∀ j : Fin k, dotProduct (A.g k) (broydenStep (E := Point) A j) = 0 := by
  -- Route correction: keep the induction at the current-stage hereditary/gradient boundary and
  -- export conjugacy later through a separate adapter.
  induction k with
  | zero =>
      refine ⟨?_, ?_⟩ <;> intro j <;> exact Fin.elim0 j
  | succ k ih =>
      cases k with
      | zero =>
          have hk : A.ε < ‖A.g 0‖ := hGenerated 0 (Nat.lt_succ_self 0)
          refine ⟨?_, ?_⟩
          · intro j
            have hj0 : (j : ℕ) = 0 := by
              simpa using j.is_lt
            have hjEq : j = 0 := Fin.ext hj0
            subst j
            rcases hBroyden.toIsBroydenClassRun.stepSpec hk with ⟨_, hsy, hyHy, hUpdate⟩
            -- The first Broyden update is exact on its own fresh secant.
            calc
              (A.matrix 1).mulVec (broydenSecant (E := Point) A.g 0)
                  =
                    (broydenClassInverseUpdate
                      (A.matrix 0)
                      (broydenStep (E := Point) A 0)
                      (broydenSecant (E := Point) A.g 0)
                      (φ 0)).mulVec
                      (broydenSecant (E := Point) A.g 0) := by
                        rw [hUpdate]
              _ = broydenStep (E := Point) A 0 := by
                    exact
                      broydenClassInverseUpdate_mulVec
                        (A.matrix 0)
                        (broydenStep (E := Point) A 0)
                        (broydenSecant (E := Point) A.g 0)
                        (φ 0)
                        hsy
                        hyHy
          · intro j
            have hj0 : (j : ℕ) = 0 := by
              simpa using j.is_lt
            have hjEq : j = 0 := Fin.ext hj0
            subst j
            -- Exact line search closes the fresh gradient orthogonality at the first stage.
            simpa using
              exactLineSearch_nextGradient_orthogonalToStep
                (A := A) φ hBroyden hGenerated
      | succ m =>
          have hPrefixGen : A.GeneratedThrough (m + 1) :=
            generatedThrough_of_le hGenerated (Nat.le_succ (m + 1))
          have hPrefix := ih hPrefixGen
          have hk : A.ε < ‖A.g (m + 1)‖ := hGenerated (m + 1) (Nat.lt_succ_self (m + 1))
          have hHsymm : (A.matrix (m + 1)).IsSymm := hBroyden.matrix_isSymm hPrefixGen
          have hCrossStepOfOld :
              ∀ {j : ℕ}, j < m + 1 →
                (A.matrix (m + 1)).mulVec (broydenSecant (E := Point) A.g j) = broydenStep (E := Point) A j →
                dotProduct (A.g (m + 1)) (broydenStep (E := Point) A j) = 0 →
                dotProduct (broydenStep (E := Point) A (m + 1)) (broydenSecant (E := Point) A.g j) = 0 := by
            intro j hj hHerOld hOrthOld
            have hSmul :
                dotProduct
                    (-(A.α (m + 1)) •
                      Matrix.toEuclideanLin (A.matrix (m + 1)) (A.g (m + 1)))
                    (broydenSecant (E := Point) A.g j)
                  =
                    -(A.α (m + 1)) *
                      dotProduct
                        (Matrix.toEuclideanLin (A.matrix (m + 1)) (A.g (m + 1)))
                        (broydenSecant (E := Point) A.g j) := by
              simpa [dotProduct] using
                smul_dotProduct
                  (-(A.α (m + 1)))
                  ((Matrix.toEuclideanLin (A.matrix (m + 1)) (A.g (m + 1))).ofLp)
                  ((broydenSecant (E := Point) A.g j).ofLp)
            have hSymmDot :
                dotProduct
                    (Matrix.toEuclideanLin (A.matrix (m + 1)) (A.g (m + 1)))
                    (broydenSecant (E := Point) A.g j)
                  =
                    dotProduct
                      (A.g (m + 1))
                      (Matrix.toEuclideanLin (A.matrix (m + 1)) (broydenSecant (E := Point) A.g j)) :=
              dotProduct_toEuclideanLin_of_isSymm
                hHsymm (A.g (m + 1)) (broydenSecant (E := Point) A.g j)
            -- Rewrite the fresh step through the current inverse-Hessian action and then move
            -- that action onto the old secant where the hereditary clause closes the pairing.
            calc
              dotProduct (broydenStep (E := Point) A (m + 1)) (broydenSecant (E := Point) A.g j)
                  =
                    dotProduct
                      (-(A.α (m + 1)) •
                        Matrix.toEuclideanLin (A.matrix (m + 1)) (A.g (m + 1)))
                      (broydenSecant (E := Point) A.g j) := by
                        rw [broydenStep_eq_negAlphaMatrixGradient (A := A) hk]
              _ =
                  -(A.α (m + 1)) *
                    dotProduct
                      (Matrix.toEuclideanLin (A.matrix (m + 1)) (A.g (m + 1)))
                      (broydenSecant (E := Point) A.g j) := by
                        exact hSmul
              _ =
                  -(A.α (m + 1)) *
                    dotProduct
                      (A.g (m + 1))
                      (Matrix.toEuclideanLin (A.matrix (m + 1)) (broydenSecant (E := Point) A.g j)) := by
                        rw [hSymmDot]
              _ = -(A.α (m + 1)) * dotProduct (A.g (m + 1)) (broydenStep (E := Point) A j) := by
                    have heq : (Matrix.toEuclideanLin (A.matrix (m + 1))
                        (broydenSecant (E := Point) A.g j)).ofLp =
                        (broydenStep (E := Point) A j).ofLp := hHerOld
                    rw [heq]
              _ = -(A.α (m + 1)) * 0 := by
                    rw [hOrthOld]
              _ = 0 := by
                    ring
          refine ⟨?_, ?_⟩
          · intro j
            rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ j.is_lt) with hjEq | hj'
            · have hFinEq : j = ⟨m + 1, Nat.lt_succ_self (m + 1)⟩ := Fin.ext hjEq
              subst j
              rcases hBroyden.toIsBroydenClassRun.stepSpec hk with ⟨_, hsy, hyHy, hUpdate⟩
              -- The fresh hereditary clause is the new-stage Broyden secant equation itself.
              calc
                (A.matrix (m + 2)).mulVec (broydenSecant (E := Point) A.g (m + 1))
                    =
                      (broydenClassInverseUpdate
                        (A.matrix (m + 1))
                        (broydenStep (E := Point) A (m + 1))
                        (broydenSecant (E := Point) A.g (m + 1))
                        (φ (m + 1))).mulVec
                        (broydenSecant (E := Point) A.g (m + 1)) := by
                          rw [hUpdate]
                _ = broydenStep (E := Point) A (m + 1) := by
                      exact
                        broydenClassInverseUpdate_mulVec
                          (A.matrix (m + 1))
                          (broydenStep (E := Point) A (m + 1))
                          (broydenSecant (E := Point) A.g (m + 1))
                          (φ (m + 1))
                          hsy
                          hyHy
            · have hHerOld :
                  (A.matrix (m + 1)).mulVec (broydenSecant (E := Point) A.g j) = broydenStep (E := Point) A j :=
                hPrefix.1 ⟨j, hj'⟩
              have hOrthOld :
                  dotProduct (A.g (m + 1)) (broydenStep (E := Point) A j) = 0 :=
                hPrefix.2 ⟨j, hj'⟩
              have hCrossStep :
                  dotProduct (broydenStep (E := Point) A (m + 1)) (broydenSecant (E := Point) A.g j) = 0 :=
                hCrossStepOfOld hj' hHerOld hOrthOld
              have hCrossSecant :
                  dotProduct (broydenSecant (E := Point) A.g (m + 1)) (broydenStep (E := Point) A j) = 0 :=
                GeneralQuasiNewtonMethod.nextSecantDotOldStep_eq_zero
                  (A := A) φ hBroyden (i := m) (j := j) hCrossStep
              have hyHz :
                  dotProduct (broydenSecant (E := Point) A.g (m + 1))
                    ((A.matrix (m + 1)).mulVec (broydenSecant (E := Point) A.g j)) = 0 := by
                rw [hHerOld]
                exact hCrossSecant
              have hMulPreserved :
                  (A.matrix (m + 2)).mulVec (broydenSecant (E := Point) A.g j) =
                    (A.matrix (m + 1)).mulVec (broydenSecant (E := Point) A.g j) := by
                rcases hBroyden.toIsBroydenClassRun.stepSpec hk with ⟨_, _, _, hUpdate⟩
                rw [hUpdate]
                exact
                  broydenClassInverseUpdate_mulVec_of_crossOrthogonal
                    (A.matrix (m + 1))
                    hHsymm
                    (broydenStep (E := Point) A (m + 1))
                    (broydenSecant (E := Point) A.g (m + 1))
                    (broydenSecant (E := Point) A.g j)
                    (φ (m + 1))
                    hCrossStep
                    hyHz
              -- Old hereditary clauses persist because the fresh rank-two correction vanishes.
              exact hMulPreserved.trans hHerOld
          · intro j
            rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ j.is_lt) with hjEq | hj'
            · have hFinEq : j = ⟨m + 1, Nat.lt_succ_self (m + 1)⟩ := Fin.ext hjEq
              subst j
              -- Exact line search supplies the fresh gradient orthogonality on the newest step.
              simpa using
                exactLineSearch_nextGradient_orthogonalToStep
                  (A := A) φ hBroyden hGenerated
            · have hHerOld :
                  (A.matrix (m + 1)).mulVec (broydenSecant (E := Point) A.g j) = broydenStep (E := Point) A j :=
                hPrefix.1 ⟨j, hj'⟩
              have hOrthOld :
                  dotProduct (A.g (m + 1)) (broydenStep (E := Point) A j) = 0 :=
                hPrefix.2 ⟨j, hj'⟩
              have hCrossStep :
                  dotProduct (broydenStep (E := Point) A (m + 1)) (broydenSecant (E := Point) A.g j) = 0 :=
                hCrossStepOfOld hj' hHerOld hOrthOld
              have hCrossSecant :
                  dotProduct (broydenSecant (E := Point) A.g (m + 1)) (broydenStep (E := Point) A j) = 0 :=
                GeneralQuasiNewtonMethod.nextSecantDotOldStep_eq_zero
                  (A := A) φ hBroyden (i := m) (j := j) hCrossStep
              have hSecantSplit :
                  dotProduct (broydenSecant (E := Point) A.g (m + 1)) (broydenStep (E := Point) A j)
                    =
                      dotProduct (A.g (m + 2)) (broydenStep (E := Point) A j) -
                        dotProduct (A.g (m + 1)) (broydenStep (E := Point) A j) := by
                simpa [broydenSecant, dotProduct] using
                  sub_dotProduct
                    (A.g (m + 2)).ofLp
                    (A.g (m + 1)).ofLp
                    ((broydenStep (E := Point) A j).ofLp)
              -- Split the fresh secant difference and reuse the old gradient orthogonality.
              linarith

/-- Helper for Theorem 5 2 1: once the current matrix is exact on an earlier secant and the
current gradient is orthogonal to the corresponding earlier step, the fresh realized Broyden step
is `G`-conjugate to that earlier step. -/
theorem freshStageConjugateToEarlierStep
    (A : GeneralQuasiNewtonMethod f)
    (φ : ℕ → ℝ)
    (hBroyden : IsBroydenClassMethod A φ)
    {k j : ℕ}
    (hGenerated : A.GeneratedThrough (k + 1))
    (hj : j < k)
    (hHer :
      (A.matrix k).mulVec (broydenSecant (E := Point) A.g j) = broydenStep (E := Point) A j)
    (hOrth : dotProduct (A.g k) (broydenStep (E := Point) A j) = 0) :
    dotProduct (broydenStep (E := Point) A k) (G.mulVec (broydenStep (E := Point) A j)) = 0 := by
  have hOldSecantDot :
      dotProduct (broydenStep (E := Point) A k) (G.mulVec (broydenStep (E := Point) A j)) =
        dotProduct (broydenStep (E := Point) A k) (broydenSecant (E := Point) A.g j) := by
    have hSecant :
        G.mulVec ((broydenStep (E := Point) A j).ofLp) = (broydenSecant (E := Point) A.g j).ofLp := by
      ext p
      simpa [Matrix.toEuclideanLin, Matrix.toLpLin_apply] using
        congrArg (fun v : Point ↦ v p)
          (quadraticSecant_eq_hessianStep (A := A) φ hBroyden j).symm
    -- Rewrite the old secant exactly once into the quadratic Hessian action.
    simpa [dotProduct] using
      congrArg
        (fun v : Fin n → ℝ ↦ (broydenStep (E := Point) A k).ofLp ⬝ᵥ v)
        hSecant
  cases k with
  | zero =>
      exact (Nat.not_lt_zero _ hj).elim
  | succ i =>
      have hj' : j ≤ i := Nat.le_of_lt_succ hj
      -- After the single quadratic rewrite, the source-shaped secant orthogonality closes it.
      calc
        dotProduct (broydenStep (E := Point) A (i + 1)) (G.mulVec (broydenStep (E := Point) A j))
            = dotProduct (broydenStep (E := Point) A (i + 1)) (broydenSecant (E := Point) A.g j) := hOldSecantDot
        _ = 0 :=
          GeneralQuasiNewtonMethod.nextStepDotOldSecant_eq_zero
            (A := A) φ hBroyden (i := i) (j := j) hGenerated hj' hHer hOrth

/-- Helper for Theorem 5 2 1: every generated Broyden-class prefix yields a `G`-conjugate family
of nonzero steps indexed by that prefix length. -/
theorem generatedStepFamily_isConjugateFamily
    (A : GeneralQuasiNewtonMethod f)
    (φ : ℕ → ℝ)
    (hBroyden : IsBroydenClassMethod A φ)
    {k : ℕ}
    (hGenerated : A.GeneratedThrough k) :
    G.IsConjugateFamily (fun i : Fin k ↦ (broydenStep (E := Point) A i).ofLp) := by
  cases k with
  | zero =>
      rw [Matrix.isConjugateFamily_iff]
      constructor
      · intro i
        exact Fin.elim0 i
      · intro i
        exact Fin.elim0 i
  | succ m =>
      rw [Matrix.isConjugateFamily_iff]
      refine ⟨?_, ?_⟩
      · intro i
        have hi : (i : ℕ) < m + 1 := i.is_lt
        have hNotStopped : A.ε < ‖A.g i‖ := hGenerated i hi
        intro hZero
        have hStep : broydenStep (E := Point) A i ≠ 0 := step_ne_zero (A := A) φ hBroyden hNotStopped
        -- Generated stages are nonterminal, so their realized steps cannot vanish.
        apply hStep
        ext p
        simpa using congrArg (fun v ↦ v p) hZero
      · intro i j hij
        have hGsymm : G.IsSymm := posDef_isSymm hBroyden.posDef
        have hSwap :
            dotProduct (broydenStep (E := Point) A i) (G.mulVec (broydenStep (E := Point) A j))
              =
                dotProduct (broydenStep (E := Point) A j) (G.mulVec (broydenStep (E := Point) A i)) := by
          -- Symmetry of `G` lets us orient each pair so the larger index is the fresh stage.
          simpa [Matrix.toEuclideanLin, Matrix.toLpLin_apply, dotProduct_comm] using
            dotProduct_toEuclideanLin_of_isSymm
              hGsymm (broydenStep (E := Point) A j) (broydenStep (E := Point) A i)
        have hPair :
            dotProduct (broydenStep (E := Point) A i) (G.mulVec (broydenStep (E := Point) A j)) = 0 := by
          rcases lt_or_gt_of_ne hij with hij' | hij'
          · have hGeneratedJ :
                A.GeneratedThrough (j : ℕ) :=
              generatedThrough_of_le hGenerated (Nat.le_of_lt j.is_lt)
            have hGeneratedJSucc :
                A.GeneratedThrough ((j : ℕ) + 1) :=
              generatedThrough_of_le hGenerated (Nat.succ_le_of_lt j.is_lt)
            have hCurrentJ :=
              currentPrefixHereditaryAndGradientOrthogonal
                (A := A) φ hBroyden hGeneratedJ
            rw [hSwap]
            exact
              freshStageConjugateToEarlierStep
                (A := A) φ hBroyden hGeneratedJSucc hij'
                (hCurrentJ.1 ⟨i, hij'⟩)
                (hCurrentJ.2 ⟨i, hij'⟩)
          · have hGeneratedI :
                A.GeneratedThrough (i : ℕ) :=
              generatedThrough_of_le hGenerated (Nat.le_of_lt i.is_lt)
            have hGeneratedISucc :
                A.GeneratedThrough ((i : ℕ) + 1) :=
              generatedThrough_of_le hGenerated (Nat.succ_le_of_lt i.is_lt)
            have hCurrentI :=
              currentPrefixHereditaryAndGradientOrthogonal
                (A := A) φ hBroyden hGeneratedI
            exact
              freshStageConjugateToEarlierStep
                (A := A) φ hBroyden hGeneratedISucc hij'
                (hCurrentI.1 ⟨j, hij'⟩)
                (hCurrentI.2 ⟨j, hij'⟩)
        simpa [Matrix.toEuclideanLin, Matrix.toLpLin_apply] using hPair

/-- Helper for Theorem 5 2 1: the current generated Broyden matrix is exact on every earlier
secant in that same generated prefix. -/
theorem hereditaryAtCurrent
    (A : GeneralQuasiNewtonMethod f)
    (φ : ℕ → ℝ)
    (hBroyden : IsBroydenClassMethod A φ)
    {k : ℕ}
    (hGenerated : A.GeneratedThrough k) :
    ∀ j : Fin k, (A.matrix k).mulVec (broydenSecant (E := Point) A.g j) = broydenStep (E := Point) A j := by
  -- Project the current-stage hereditary clause from the paired stage-local invariant.
  exact (currentPrefixHereditaryAndGradientOrthogonal (A := A) φ hBroyden hGenerated).1

/-- Helper for Theorem 5 2 1: if every positive stage before `t` is nonterminal, then the exact
line-search Broyden-class run is generated through stage `t`. -/
theorem generatedThrough_of_strictPrefixNonterminal
    (A : GeneralQuasiNewtonMethod f)
    (hStart : A.GeneratedThrough 1)
    {t : ℕ}
    (hNoTerm : ∀ i : ℕ, 1 ≤ i → i < t → ¬ A.terminatedAt i) :
    A.GeneratedThrough t := by
  -- Build the generated prefix directly from the nontermination hypotheses on the strict prefix.
  intro i hi
  cases i with
  | zero =>
      exact hStart 0 (by simp)
  | succ i =>
      exact lt_of_not_ge (hNoTerm (i + 1) (Nat.succ_le_succ (Nat.zero_le i)) hi)

/-- Helper for Theorem 5 2 1: some positive stage up to the ambient dimension must terminate,
because otherwise the generated Broyden steps would form `n + 1` conjugate nonzero directions in
an `n`-dimensional space. -/
theorem existsTerminatingStage
    (A : GeneralQuasiNewtonMethod f)
    (φ : ℕ → ℝ)
    (hBroyden : IsBroydenClassMethod A φ)
    (hStart : A.GeneratedThrough 1) :
    ∃ t : ℕ, 1 ≤ t ∧ t ≤ n ∧ A.terminatedAt t := by
  classical
  by_contra hNo
  have hNoTerm :
      ∀ i : ℕ, 1 ≤ i → i < n + 1 → ¬ A.terminatedAt i := by
    intro i hi1 hi hTerm
    exact hNo ⟨i, hi1, Nat.lt_succ_iff.mp hi, hTerm⟩
  -- If nothing terminates up to stage `n`, the run produces `n + 1` generated directions.
  have hGeneratedAll : A.GeneratedThrough (n + 1) :=
    generatedThrough_of_strictPrefixNonterminal (A := A) hStart hNoTerm
  have hFamily :
      G.IsConjugateFamily (fun i : Fin (n + 1) ↦ (broydenStep (E := Point) A i).ofLp) :=
    generatedStepFamily_isConjugateFamily (A := A) φ hBroyden hGeneratedAll
  have hLin :
      LinearIndependent ℝ (fun i : Fin (n + 1) ↦ (broydenStep (E := Point) A i).ofLp) :=
    Matrix.linearIndependent_of_isConjugateFamily hBroyden.posDef hFamily
  have hCard :
      Fintype.card (Fin (n + 1)) ≤ Module.finrank ℝ (Fin n → ℝ) :=
    hLin.fintype_card_le_finrank
  have hImpossible : n + 1 ≤ n := by
    simpa using hCard
  exact Nat.not_succ_le_self n hImpossible

/-- Helper for Chapter05 Theorem 5.2.1: the hereditary
conclusion of Chapter05 Theorem 5.2.1 says that for a positive-definite quadratic objective and
an exact
line-search Broyden-class run with symmetric positive-definite initial inverse matrix
`A.matrix0`, the hereditary property holds along every generated stage up to `m`, namely
`H (i + 1) y j = s j` for all `j ≤ i ≤ m`. -/
theorem broydenClassMethod_hereditary
    (A : GeneralQuasiNewtonMethod f)
    (φ : ℕ → ℝ)
    (hBroyden : IsBroydenClassMethod A φ)
    {m : ℕ}
    (hGenerated : A.GeneratedThrough (m + 1)) :
    ∀ ⦃i j : ℕ⦄, i ≤ m → j ≤ i →
      (A.matrix (i + 1)).mulVec (broydenSecant (E := Point) A.g j) = broydenStep (E := Point) A j := by
  intro i j hi hj
  have hGeneratedI :
      A.GeneratedThrough (i + 1) :=
    generatedThrough_of_le hGenerated (Nat.succ_le_succ hi)
  -- Shorten the generated prefix to the exact current stage and project hereditary there.
  exact hereditaryAtCurrent (A := A) φ hBroyden hGeneratedI ⟨j, Nat.lt_succ_of_le hj⟩

/-- Helper for Chapter05 Theorem 5.2.1: the conjugate-direction clause says that for a
positive-definite quadratic objective and an exact
line-search Broyden-class run with symmetric positive-definite initial inverse matrix
`A.matrix0`, the generated steps are pairwise `G`-conjugate up to `m`, namely
`s iᵀ G s j = 0` whenever `j < i ≤ m`. -/
theorem broydenClassMethod_conjugateDirections
    (A : GeneralQuasiNewtonMethod f)
    (φ : ℕ → ℝ)
    (hBroyden : IsBroydenClassMethod A φ)
    {m : ℕ}
    (hGenerated : A.GeneratedThrough (m + 1)) :
    ∀ ⦃i j : ℕ⦄, i ≤ m → j < i →
      dotProduct (broydenStep (E := Point) A i) (G.mulVec (broydenStep (E := Point) A j)) = 0 := by
  intro i j hi hj
  have hGeneratedI :
      A.GeneratedThrough i :=
    generatedThrough_of_le hGenerated (Nat.le_succ_of_le hi)
  have hGeneratedISucc :
      A.GeneratedThrough (i + 1) :=
    generatedThrough_of_le hGenerated (Nat.succ_le_succ hi)
  have hCurrentI :=
    currentPrefixHereditaryAndGradientOrthogonal
      (A := A) φ hBroyden hGeneratedI
  -- Reuse the fresh-stage adapter at stage `i` after shortening to that exact prefix.
  exact
    freshStageConjugateToEarlierStep
      (A := A) φ hBroyden hGeneratedISucc hj
      (hCurrentI.1 ⟨j, hj⟩)
      (hCurrentI.2 ⟨j, hj⟩)

/-- Helper for Chapter05 Theorem 5.2.1: if the exact line-search Broyden-class run on a quadratic
objective with symmetric positive-definite initial inverse matrix `A.matrix0` and
positive-definite Hessian `G` has its first stage generated, remains nonterminal through the
first `n` directions, and terminates at stage `n`, then `A.matrix n = G⁻¹`. -/
theorem broydenClassMethod_finalInverse
    (A : GeneralQuasiNewtonMethod f)
    (φ : ℕ → ℝ)
    (hBroyden : IsBroydenClassMethod A φ)
    (hStart : A.GeneratedThrough 1)
    (hGenerated : A.GeneratedThrough n)
    (hTerm : A.terminatedAt n) :
    A.matrix n = G⁻¹ := by
  have hFamily :
      G.IsConjugateFamily (fun j : Fin n ↦ (broydenStep (E := Point) A j).ofLp) :=
    generatedStepFamily_isConjugateFamily (A := A) φ hBroyden hGenerated
  have hLin :
      LinearIndependent ℝ (fun j : Fin n ↦ (broydenStep (E := Point) A j).ofLp) :=
    Matrix.linearIndependent_of_isConjugateFamily hBroyden.posDef hFamily
  have hCard :
      Fintype.card (Fin n) = Module.finrank ℝ (Fin n → ℝ) := by
    simp
  have hSpan :
      Submodule.span ℝ (Set.range fun j : Fin n ↦ (broydenStep (E := Point) A j).ofLp) = ⊤ := by
    exact hLin.span_eq_top_of_card_eq_finrank' hCard
  let stepBasis : Module.Basis (Fin n) ℝ (Fin n → ℝ) :=
    Module.Basis.mk hLin hSpan.ge
  have hExact :
      ∀ j : Fin n,
        (A.matrix n * G).mulVec ((broydenStep (E := Point) A j).ofLp) =
          (broydenStep (E := Point) A j).ofLp := by
    intro j
    have hSecant :
        G.mulVec ((broydenStep (E := Point) A j).ofLp) = (broydenSecant (E := Point) A.g j).ofLp := by
      ext p
      simpa [Matrix.toEuclideanLin, Matrix.toLpLin_apply] using
        congrArg (fun v : Point ↦ v p)
          (quadraticSecant_eq_hessianStep (A := A) φ hBroyden j).symm
    -- Combine the quadratic secant identity with hereditary exactness at the current stage.
    calc
      (A.matrix n * G).mulVec ((broydenStep (E := Point) A j).ofLp)
          = (A.matrix n).mulVec (G.mulVec ((broydenStep (E := Point) A j).ofLp)) := by
              rw [Matrix.mulVec_mulVec]
      _ = (A.matrix n).mulVec ((broydenSecant (E := Point) A.g j).ofLp) := by
            rw [hSecant]
      _ = (broydenStep (E := Point) A j).ofLp := hereditaryAtCurrent (A := A) φ hBroyden hGenerated j
  have hmul : A.matrix n * G = 1 := by
    -- Compare `A.matrix n * G` with the identity on the basis formed by the generated steps.
    apply Matrix.toLin'.injective
    exact stepBasis.ext fun j ↦ by
      have hExactStep :
          (A.matrix n * G).mulVec ((broydenStep (E := Point) A j).ofLp) =
            (broydenStep (E := Point) A j).ofLp :=
        hExact j
      simpa [stepBasis, Module.Basis.mk_apply, Matrix.toLin'_apply] using hExactStep
  let _ := hBroyden.posDef.isUnit.invertible
  have _hStart := hStart
  have _hTerm := hTerm
  -- Cancel the positive-definite Hessian at the matrix level once exactness on the step basis
  -- shows `A.matrix n * G = 1`.
  calc
    A.matrix n = A.matrix n * 1 := by simp
    _ = A.matrix n * (G * G⁻¹) := by rw [Matrix.mul_inv_of_invertible]
    _ = (A.matrix n * G) * G⁻¹ := by rw [Matrix.mul_assoc]
    _ = 1 * G⁻¹ := by rw [hmul]
    _ = G⁻¹ := by simp

/-- Helper for Theorem 5 2 1: the strengthened prefix-invariant package at the least terminating
stage records hereditary exactness, pairwise `G`-conjugacy, the dimension bound, and the
full-length inverse conclusion. -/
theorem broydenClassMethod_prefixInvariants
    (A : GeneralQuasiNewtonMethod f)
    (φ : ℕ → ℝ)
    (hBroyden : IsBroydenClassMethod A φ)
    (hStart : A.GeneratedThrough 1) :
    ∃ m : ℕ,
      And (A.GeneratedThrough (m + 1))
        (And (A.terminatedAt (m + 1))
          (And (m + 1 ≤ n)
            (And
              (∀ ⦃i j : ℕ⦄, i ≤ m → j ≤ i →
                (A.matrix (i + 1)).mulVec (broydenSecant (E := Point) A.g j) = broydenStep (E := Point) A j)
              (And
                (∀ ⦃i j : ℕ⦄, i ≤ m → j < i →
                  dotProduct (broydenStep (E := Point) A i) (G.mulVec (broydenStep (E := Point) A j)) = 0)
                (m + 1 = n → A.matrix n = G⁻¹))))) := by
  classical
  have hExistsTerm :
      ∃ t : ℕ, 1 ≤ t ∧ t ≤ n ∧ A.terminatedAt t := by
    by_contra hNo
    have hNoTerm :
        ∀ i : ℕ, 1 ≤ i → i < n + 1 → ¬ A.terminatedAt i := by
      intro i hi1 hi hTerm
      exact hNo ⟨i, hi1, Nat.lt_succ_iff.mp hi, hTerm⟩
    have hGeneratedAll : A.GeneratedThrough (n + 1) :=
      generatedThrough_of_strictPrefixNonterminal (A := A) hStart hNoTerm
    have hFamily :
        G.IsConjugateFamily (fun i : Fin (n + 1) ↦ (broydenStep (E := Point) A i).ofLp) :=
      generatedStepFamily_isConjugateFamily (A := A) φ hBroyden hGeneratedAll
    have hLin :
        LinearIndependent ℝ (fun i : Fin (n + 1) ↦ (broydenStep (E := Point) A i).ofLp) :=
      Matrix.linearIndependent_of_isConjugateFamily hBroyden.posDef hFamily
    have hCard :
        Fintype.card (Fin (n + 1)) ≤ Module.finrank ℝ (Fin n → ℝ) :=
      hLin.fintype_card_le_finrank
    have hImpossible : n + 1 ≤ n := by
      simpa using hCard
    exact Nat.not_succ_le_self n hImpossible
  let t := Nat.find hExistsTerm
  have ht1 : 1 ≤ t := (Nat.find_spec hExistsTerm).1
  have htn : t ≤ n := (Nat.find_spec hExistsTerm).2.1
  have hTerm : A.terminatedAt t := (Nat.find_spec hExistsTerm).2.2
  have hNoTermBefore :
      ∀ i : ℕ, 1 ≤ i → i < t → ¬ A.terminatedAt i := by
    intro i hi1 hi hTermI
    have hWitness : 1 ≤ i ∧ i ≤ n ∧ A.terminatedAt i :=
      ⟨hi1, Nat.le_trans (Nat.le_of_lt hi) htn, hTermI⟩
    exact Nat.not_le_of_lt hi (Nat.find_min' hExistsTerm hWitness)
  have hGenerated : A.GeneratedThrough t :=
    generatedThrough_of_strictPrefixNonterminal (A := A) hStart hNoTermBefore
  have ht_eq : t - 1 + 1 = t := Nat.sub_add_cancel ht1
  have hGeneratedPred : A.GeneratedThrough (t - 1 + 1) := by
    simpa [ht_eq] using hGenerated
  have hTermPred : A.terminatedAt (t - 1 + 1) := by
    simpa [ht_eq] using hTerm
  refine ⟨t - 1, ?_⟩
  refine ⟨?_, ?_⟩
  · -- Reindex the least terminating stage as `m = t - 1`.
    exact hGeneratedPred
  · refine ⟨?_, ?_⟩
    · -- The chosen stage is the first terminating index.
      exact hTermPred
    · refine ⟨?_, ?_⟩
      · -- Finite-dimensional conjugacy bounds the generated prefix length by `n`.
        simpa [ht_eq] using htn
      · refine ⟨?_, ?_⟩
        · -- Export the hereditary projection at the least terminating stage.
          exact broydenClassMethod_hereditary (A := A) φ hBroyden hGeneratedPred
        · refine ⟨?_, ?_⟩
          · -- Export the conjugacy projection at the same stage.
            exact broydenClassMethod_conjugateDirections (A := A) φ hBroyden hGeneratedPred
          · intro hm
            have ht_eq_n : t = n := by
              simpa [ht_eq] using hm
            have hGeneratedN : A.GeneratedThrough n := by
              simpa [ht_eq_n] using hGenerated
            have hTermN : A.terminatedAt n := by
              simpa [ht_eq_n] using hTerm
            -- In the full-length case, the terminal inverse matches `G⁻¹`.
            exact broydenClassMethod_finalInverse (A := A) φ hBroyden hStart hGeneratedN hTermN

/-- Theorem 5 2 1 (Chapter05 Theorem 5.2.1, Quadratic Termination Theorem of Broyden Class): if
an exact line-search Broyden-class run on a quadratic objective with symmetric positive-definite
initial inverse matrix `A.matrix0` and positive-definite Hessian `G` has its first stage
generated, then it terminates after some stages `0, ..., m`, with termination at stage `m + 1`.
-/
theorem broydenClassMethod_quadraticTermination
    (A : GeneralQuasiNewtonMethod f)
    (φ : ℕ → ℝ)
    (hBroyden : IsBroydenClassMethod A φ)
    (hStart : A.GeneratedThrough 1) :
    ∃ m : ℕ, A.GeneratedThrough (m + 1) ∧
      A.terminatedAt (m + 1) := by
  classical
  have hExistsTerm :
      ∃ t : ℕ, 1 ≤ t ∧ t ≤ ambientPointDim b ∧ A.terminatedAt t := by
    by_contra hNo
    have hNoTerm :
        ∀ i : ℕ, 1 ≤ i → i < ambientPointDim b + 1 → ¬ A.terminatedAt i := by
      intro i hi1 hi hTerm
      exact hNo ⟨i, hi1, Nat.lt_succ_iff.mp hi, hTerm⟩
    have hGeneratedAll : A.GeneratedThrough (ambientPointDim b + 1) :=
      generatedThrough_of_strictPrefixNonterminal (A := A) hStart hNoTerm
    have hFamily :
        G.IsConjugateFamily (fun i : Fin (ambientPointDim b + 1) ↦ (broydenStep (E := Point) A i).ofLp) :=
      generatedStepFamily_isConjugateFamily (A := A) φ hBroyden hGeneratedAll
    have hLin :
        LinearIndependent ℝ (fun i : Fin (ambientPointDim b + 1) ↦ (broydenStep (E := Point) A i).ofLp) :=
      Matrix.linearIndependent_of_isConjugateFamily hBroyden.posDef hFamily
    have hCard := hLin.fintype_card_le_finrank
    have hImpossible : ambientPointDim b + 1 ≤ ambientPointDim b := by
      simpa [ambientPointDim] using hCard
    exact Nat.not_succ_le_self (ambientPointDim b) hImpossible
  let t := Nat.find hExistsTerm
  have ht1 : 1 ≤ t := (Nat.find_spec hExistsTerm).1
  have hTerm : A.terminatedAt t := (Nat.find_spec hExistsTerm).2.2
  have hNoTermBefore :
      ∀ i : ℕ, 1 ≤ i → i < t → ¬ A.terminatedAt i := by
    intro i hi1 hi hTermI
    have htn : i ≤ ambientPointDim b :=
      Nat.le_trans (Nat.le_of_lt hi) (Nat.find_spec hExistsTerm).2.1
    have hWitness : 1 ≤ i ∧ i ≤ ambientPointDim b ∧ A.terminatedAt i :=
      ⟨hi1, htn, hTermI⟩
    exact Nat.not_le_of_lt hi (Nat.find_min' hExistsTerm hWitness)
  have hGenerated : A.GeneratedThrough t :=
    generatedThrough_of_strictPrefixNonterminal (A := A) hStart hNoTermBefore
  have ht_eq : t - 1 + 1 = t := Nat.sub_add_cancel ht1
  refine ⟨t - 1, ?_⟩
  constructor
  · -- Reindex the least terminating stage as `m = t - 1`.
    simpa [ht_eq] using hGenerated
  · -- The same reindexing transports the termination witness.
    simpa [ht_eq] using hTerm

/-- Helper for Chapter05 Theorem 5.2.1: if the exact line-search Broyden-class run on a quadratic
objective with symmetric positive-definite initial inverse matrix `A.matrix0` and
positive-definite Hessian `G` is generated through stage `m` and terminates at stage `m + 1`,
then the termination index satisfies the book's bound `m + 1 ≤ n`. -/
theorem broydenClassMethod_terminationBound
    (A : GeneralQuasiNewtonMethod f)
    (φ : ℕ → ℝ)
    (hBroyden : IsBroydenClassMethod A φ)
    {m : ℕ}
    (hGenerated : A.GeneratedThrough (m + 1))
    (hTerm : A.terminatedAt (m + 1)) :
    m + 1 ≤ n := by
  let d : Fin (m + 1) → Fin n → ℝ := fun i ↦ (broydenStep (E := Point) A i).ofLp
  have hFamily : G.IsConjugateFamily d := by
    simpa [d] using generatedStepFamily_isConjugateFamily (A := A) φ hBroyden hGenerated
  have hLin : LinearIndependent ℝ d :=
    Matrix.linearIndependent_of_isConjugateFamily hBroyden.posDef hFamily
  have hCard :
      Fintype.card (Fin (m + 1)) ≤ Module.finrank ℝ (Fin n → ℝ) :=
    hLin.fintype_card_le_finrank
  have _hTerm := hTerm
  -- The ambient Euclidean space has dimension `n`, so the generated prefix cannot be longer.
  simpa using hCard

end BroydenClassMethod

end GeneralQuasiNewtonMethod

end
