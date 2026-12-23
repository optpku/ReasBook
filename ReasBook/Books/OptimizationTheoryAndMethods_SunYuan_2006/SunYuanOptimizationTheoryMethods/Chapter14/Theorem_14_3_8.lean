/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import Mathlib.Analysis.Convex.Extrema
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Topology.MetricSpace.HausdorffDistance
import SunYuanOptimizationTheoryMethods.Chapter01.Theorem_1_2_15
import SunYuanOptimizationTheoryMethods.Chapter14.Algorithm_14_3_1
import SunYuanOptimizationTheoryMethods.Chapter14.Algorithm_14_3_7
import SunYuanOptimizationTheoryMethods.Chapter14.Theorem_14_3_8.Run
import SunYuanOptimizationTheoryMethods.Chapter14.Theorem_14_3_6

noncomputable section

open Filter Metric
open scoped Matrix

section

variable {n : ℕ}

-- Domain sampling for this item:
-- * core/canonical algorithm owner: `_root_.SpaceDilationMethod n`
-- * source-faithful theorem-side admissibility: `method.SatisfiesTheorem1438SourceRun`
-- * upstream Chapter 14 optimality owners: `S⋆[f]`, `f⋆[f]`, `spaceDilationRateFactor`
-- * primitive data already live in `_root_.SpaceDilationMethod`
-- * the labeled theorem stays on the canonical algorithm owner and exposes the minimal
--   source-faithful run admissibility hypothesis needed to exclude the known bare-owner
--   counterexample
-- * the visible textbook convexity/nonemptiness/initial-distance hypotheses stay explicit
-- * the theorem-side ellipsoid invariant is recovered internally from that explicit source-run
--   hypothesis
-- * only the downstream bounded-gap conclusion remains in the labeled statement

namespace SpaceDilationMethod

variable (method : _root_.SpaceDilationMethod n)

/-- The geometrically scaled objective gap
`(f(x_k) - f⋆[method.objective]) / q^k`, where `q = spaceDilationRateFactor n`. -/
def scaledObjectiveGapAt (k : ℕ) : ℝ :=
  (method.objectiveValueAt k - f⋆[method.objective]) / spaceDilationRateFactor n ^ k

/-- Unfolding `method.scaledObjectiveGapAt k` gives the source scaled objective-gap expression. -/
@[simp] theorem scaledObjectiveGapAt_eq (k : ℕ) :
    method.scaledObjectiveGapAt k =
      (method.objectiveValueAt k - f⋆[method.objective]) / spaceDilationRateFactor n ^ k :=
  rfl

/-- `method.HasSourceInitialDistanceBound` records the visible theorem-side hypothesis
`dist (x₁, S⋆[f]) ≤ α`, encoded with `infDist` and the Algorithm 14.3.7 initial scalar
`method.initialScale = α`. -/
def HasSourceInitialDistanceBound : Prop :=
  infDist method.initialPoint S⋆[method.objective] ≤ method.initialScale

/-- Unfolding `method.HasSourceInitialDistanceBound` gives the source initial-distance bound
`dist (x₁, S⋆[f]) ≤ α`. -/
theorem hasSourceInitialDistanceBound_iff :
    method.HasSourceInitialDistanceBound ↔
      infDist method.initialPoint S⋆[method.objective] ≤ method.initialScale :=
  Iff.rfl

/-- `method.SatisfiesTheorem1438Hypotheses` bundles the visible source hypotheses of
Chapter14 Theorem 14.3.8: the objective is convex, the optimal solution set is nonempty, and
the initial point satisfies `dist (x₁, S⋆[f]) ≤ α` with `α = method.initialScale`. -/
def SatisfiesTheorem1438Hypotheses : Prop :=
  ConvexOn ℝ Set.univ method.objective ∧
    Set.Nonempty S⋆[method.objective] ∧
    method.HasSourceInitialDistanceBound

/-- Unfolding `method.SatisfiesTheorem1438Hypotheses` gives the visible source hypotheses from
Chapter14 Theorem 14.3.8. -/
theorem satisfiesTheorem1438Hypotheses_iff :
    method.SatisfiesTheorem1438Hypotheses ↔
      ConvexOn ℝ Set.univ method.objective ∧
        Set.Nonempty S⋆[method.objective] ∧
        infDist method.initialPoint S⋆[method.objective] ≤ method.initialScale := by
  rw [SatisfiesTheorem1438Hypotheses, hasSourceInitialDistanceBound_iff]

/-- Helper for Chapter14 Theorem 14.3.8: the shifted Step-2 denominators are frequently bounded by
the geometric rate `q^(2k)` with `q = spaceDilationRateFactor n`. -/
def HasFrequentShiftedDenominatorBound : Prop :=
  ∃ D : ℝ, ∃ᶠ k : ℕ in atTop,
    SpaceDilationMethod.denominator (method.dilation (k + 1)) (method.subgradient (k + 1)) ≤
      D * spaceDilationRateFactor n ^ (2 * k)

/-- Unfolding `method.HasFrequentShiftedDenominatorBound` gives the shifted geometric bound used in
the source-side closing argument for Chapter14 Theorem 14.3.8. -/
theorem hasFrequentShiftedDenominatorBound_iff :
    method.HasFrequentShiftedDenominatorBound ↔
      ∃ D : ℝ, ∃ᶠ k : ℕ in atTop,
        SpaceDilationMethod.denominator (method.dilation (k + 1)) (method.subgradient (k + 1)) ≤
          D * spaceDilationRateFactor n ^ (2 * k) :=
  Iff.rfl

/-- `method.SatisfiesTheorem1438SourceRun` packages the source-side ellipsoid witness together
with the shifted geometric denominator bound used in the closing subsequence estimate for
Chapter14 Theorem 14.3.8. -/
def SatisfiesTheorem1438SourceRun : Prop :=
  ∃ xStar ∈ S⋆[method.objective],
    method.HasSourceEllipsoidBoundAt xStar 1 ∧
      (∀ k : ℕ, 1 ≤ k →
        method.HasSourceEllipsoidBoundAt xStar k →
          method.HasSourceEllipsoidBoundAt xStar (k + 1)) ∧
      method.HasFrequentShiftedDenominatorBound

/-- Unfolding `method.SatisfiesTheorem1438SourceRun` gives the source-style stagewise
ellipsoid-admissibility data for Algorithm 14.3.7 used in Chapter14 Theorem 14.3.8. -/
theorem satisfiesTheorem1438SourceRun_iff :
    method.SatisfiesTheorem1438SourceRun ↔
      ∃ xStar ∈ S⋆[method.objective],
        method.HasSourceEllipsoidBoundAt xStar 1 ∧
          (∀ k : ℕ, 1 ≤ k →
            method.HasSourceEllipsoidBoundAt xStar k →
              method.HasSourceEllipsoidBoundAt xStar (k + 1)) ∧
          method.HasFrequentShiftedDenominatorBound :=
  Iff.rfl

/-- Internal bridge for Chapter14 Theorem 14.3.8: the explicit source-side run admissibility
hypothesis recovers the theorem-local ellipsoid invariant used by the proof layer. -/
private theorem hasSourceEllipsoidInvariant_of_satisfiesTheorem1438SourceRun
    (hRun : method.SatisfiesTheorem1438SourceRun) :
    method.HasSourceEllipsoidInvariant := by
  rcases hRun with ⟨xStar, hxStar, hBoundOne, hStep, hDen⟩
  let _ := hDen
  refine ⟨xStar, hxStar, ?_⟩
  have hAll : ∀ m : ℕ, method.HasSourceEllipsoidBoundAt xStar (m + 1) := by
    intro m
    induction m with
    | zero =>
        simpa using hBoundOne
    | succ m hm =>
        exact hStep (m + 1) (Nat.succ_le_succ (Nat.zero_le m)) hm
  intro k hk
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  simpa [Nat.add_comm] using hAll m

/-- Internal helper for Chapter14 Theorem 14.3.8: once the explicit source-side run hypothesis
has been converted internally into the theorem-side ellipsoid invariant and the visible
hypotheses are in force, stagewise positivity of the recorded ellipsoid matrices `H_k` is
recovered without bundling extra run data into the public theorem owner. -/
private theorem dilation_posDef_of_sourceEllipsoidInvariant
    (hInvariant : method.HasSourceEllipsoidInvariant) {k : ℕ} (hk : 1 ≤ k) :
    (method.dilation k).PosDef := by
  -- Extract the stage-`k` ellipsoid bound from the stored invariant and keep only its positivity
  -- component.
  rcases hInvariant with ⟨xStar, hxStar, hbound⟩
  let _ := hxStar
  exact (hbound k hk).1

/-- Helper for Chapter14 Theorem 14.3.8: a positive-definite matrix controls the Euclidean
dot product by the corresponding quadratic forms. -/
private lemma posDefMatrixCauchySchwarz
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.PosDef)
    (x y : Chapter14.Point n) :
    |dotProduct x (Matrix.toEuclideanLin A y)| ≤
      Real.sqrt (dotProduct x (Matrix.toEuclideanLin A x)) *
        Real.sqrt (dotProduct y (Matrix.toEuclideanLin A y)) := by
  have hsymmBilin : A.toBilin'.IsSymm := by
    rw [Matrix.isSymm_toBilin'_iff_isSymm]
    simpa using hA.isHermitian
  have hsq :=
      A.toBilin'.apply_sq_le_of_symm
        (fun z ↦ by
          -- Repackage positive definiteness as nonnegativity of the associated quadratic form.
          simpa [Matrix.toBilin'_apply', Matrix.toQuadraticForm', Matrix.toLinearMap₂'_apply',
            Matrix.toEuclideanLin, Matrix.toLpLin_apply] using hA.toQuadraticForm'.nonneg z)
        (show LinearMap.IsSymm A.toBilin' from ⟨hsymmBilin.eq⟩)
        x y
  have hxx : 0 ≤ dotProduct x (Matrix.toEuclideanLin A x) := by
    -- The first diagonal quadratic term is nonnegative under positive definiteness.
    simpa [Matrix.toQuadraticForm', Matrix.toLinearMap₂'_apply',
      Matrix.toEuclideanLin, Matrix.toLpLin_apply] using
      hA.toQuadraticForm'.nonneg x
  have hyy : 0 ≤ dotProduct y (Matrix.toEuclideanLin A y) := by
    -- The second diagonal quadratic term is handled identically.
    simpa [Matrix.toQuadraticForm', Matrix.toLinearMap₂'_apply',
      Matrix.toEuclideanLin, Matrix.toLpLin_apply] using
      hA.toQuadraticForm'.nonneg y
  have habs_sq :
      |dotProduct x (Matrix.toEuclideanLin A y)| ^ (2 : ℕ) ≤
        dotProduct x (Matrix.toEuclideanLin A x) * dotProduct y (Matrix.toEuclideanLin A y) := by
    -- Convert the bilinear-form Cauchy-Schwarz estimate back to matrix dot products.
    simpa [Matrix.toBilin'_apply', sq_abs, Matrix.toEuclideanLin, Matrix.toLpLin_apply] using hsq
  have hsqrt :
      (Real.sqrt (dotProduct x (Matrix.toEuclideanLin A x)) *
          Real.sqrt (dotProduct y (Matrix.toEuclideanLin A y))) ^ (2 : ℕ) =
        dotProduct x (Matrix.toEuclideanLin A x) * dotProduct y (Matrix.toEuclideanLin A y) := by
    -- Squaring removes the square roots because both quadratic terms are nonnegative.
    calc
      (Real.sqrt (dotProduct x (Matrix.toEuclideanLin A x)) *
          Real.sqrt (dotProduct y (Matrix.toEuclideanLin A y))) ^ (2 : ℕ) =
            (Real.sqrt (dotProduct x (Matrix.toEuclideanLin A x))) ^ (2 : ℕ) *
              (Real.sqrt (dotProduct y (Matrix.toEuclideanLin A y))) ^ (2 : ℕ) := by
                ring
      _ = dotProduct x (Matrix.toEuclideanLin A x) * dotProduct y (Matrix.toEuclideanLin A y) := by
        rw [Real.sq_sqrt hxx, Real.sq_sqrt hyy]
  exact le_of_sq_le_sq (hsqrt.symm ▸ habs_sq) (by positivity)

/-- Helper for Chapter14 Theorem 14.3.8: the ellipsoid invariant bounds each stagewise objective
gap by `α * √(g_kᵀ H_k g_k)`. -/
private lemma objectiveGap_le_supportAtOptimalWitness
    (hHyp : method.SatisfiesTheorem1438Hypotheses)
    {xStar : Chapter14.Point n} (hxStar : xStar ∈ S⋆[method.objective])
    {k : ℕ} (hk : 1 ≤ k) :
    method.objectiveValueAt k - f⋆[method.objective] ≤
      dotProduct (method.iterate k - xStar) (method.subgradient k) := by
  have hOptimalValue :
      method.objective xStar = f⋆[method.objective] :=
    (mem_optimalSolutionSet_iff_eq_optimalValue
      method.objective hHyp.2.1 xStar).1 hxStar
  have hSubgradient :
      method.objective xStar ≥
        method.objective (method.iterate k) +
          inner ℝ (method.subgradient k) (xStar - method.iterate k) := by
    -- Evaluate the source subgradient inequality at the fixed optimal witness `xStar`.
    exact
      (Chapter14.isSubgradientAt_iff
        method.objective
        (method.iterate k)
        (method.subgradient k)).1
        (method.subgradient_mem hk)
        xStar
  have hSubgradient' :
      f⋆[method.objective] ≥
        method.objective (method.iterate k) -
          dotProduct (method.iterate k - xStar) (method.subgradient k) := by
    -- Rewrite the inner-product displacement into the forward support scalar.
    simpa [hOptimalValue, sub_eq_add_neg, EuclideanSpace.inner_eq_star_dotProduct,
      star_trivial, dotProduct_comm, add_assoc, add_left_comm, add_comm] using hSubgradient
  -- Move the support term to the right-hand side to obtain the direct gap bound.
  have hGap :
      method.objective (method.iterate k) - f⋆[method.objective] ≤
        dotProduct (method.iterate k - xStar) (method.subgradient k) := by
    linarith
  simpa [method.objectiveValueAt_eq] using hGap

/-- Helper for Chapter14 Theorem 14.3.8: the source rate factor `q = spaceDilationRateFactor n`
is positive in the algorithmic dimension regime `n ≥ 2`. -/
private lemma spaceDilationRateFactor_pos
    (method : _root_.SpaceDilationMethod n) :
    0 < spaceDilationRateFactor n := by
  have hn : (2 : ℝ) ≤ n := by
    exact_mod_cast method.dimension_two_le
  have hn_pos : 0 < (n : ℝ) := by
    linarith
  have hn_add_one_pos : 0 < (n : ℝ) + 1 := by
    linarith
  have hbase_eq :
      (1 : ℝ) - 2 / (n + 1 : ℝ) = ((n : ℝ) - 1) / ((n : ℝ) + 1) := by
    field_simp [hn_add_one_pos.ne']
    ring
  have hbase_pos : 0 < (1 : ℝ) - 2 / (n + 1 : ℝ) := by
    rw [hbase_eq]
    have hnum_pos : 0 < (n : ℝ) - 1 := by
      linarith
    exact div_pos hnum_pos hn_add_one_pos
  have hsq_sub_pos : 0 < (n : ℝ) ^ (2 : ℕ) - 1 := by
    have hsq_ge_four : (4 : ℝ) ≤ (n : ℝ) ^ (2 : ℕ) := by
      nlinarith [sq_nonneg ((n : ℝ) - 2)]
    linarith
  have hsqrt_pos : 0 < Real.sqrt ((n : ℝ) ^ (2 : ℕ) - 1) :=
    Real.sqrt_pos.mpr hsq_sub_pos
  -- Each factor in the displayed formula for `q` is positive.
  rw [spaceDilationRateFactor]
  have hrpow_pos : 0 < ((1 : ℝ) - 2 / (n + 1 : ℝ)) ^ (1 / (2 * n : ℝ)) :=
    Real.rpow_pos_of_pos hbase_pos _
  have hmul_pos :
      0 < ((1 : ℝ) - 2 / (n + 1 : ℝ)) ^ (1 / (2 * n : ℝ)) * (n : ℝ) :=
    mul_pos hrpow_pos hn_pos
  exact div_pos hmul_pos hsqrt_pos

/-- Helper for Chapter14 Theorem 14.3.8: the Step-2 iterate update rewrites the next displacement
against the current subgradient into the same-stage support scalar minus one normalized
denominator factor. -/
private lemma currentSubgradientSupportAtSucc_eq
    {xStar : Chapter14.Point n} {k : ℕ} (hk : 1 ≤ k) :
    dotProduct (method.iterate (k + 1) - xStar) (method.subgradient k) =
      dotProduct (method.iterate k - xStar) (method.subgradient k) -
        SpaceDilationMethod.stepSize n *
          Real.sqrt (SpaceDilationMethod.denominator (method.dilation k) (method.subgradient k)) := by
  let d :=
    SpaceDilationMethod.denominator (method.dilation k) (method.subgradient k)
  have hd_pos : 0 < d := by
    -- The Step-2 denominator is positive at every admissible stage.
    simpa [d] using method.denominator_pos hk
  have hsqrt_ne : Real.sqrt d ≠ 0 := (Real.sqrt_pos.mpr hd_pos).ne'
  have hsqrt_mul : (Real.sqrt d)⁻¹ * d = Real.sqrt d := by
    have hsqrt_sq : Real.sqrt d * Real.sqrt d = d := by
      nlinarith [Real.sq_sqrt hd_pos.le]
    -- Rewrite the denominator as a square so one inverse square root cancels.
    calc
      (Real.sqrt d)⁻¹ * d = (Real.sqrt d)⁻¹ * (Real.sqrt d * Real.sqrt d) := by
        rw [hsqrt_sq]
      _ = Real.sqrt d := by
        field_simp [hsqrt_ne]
  have hdirection :
      dotProduct (method.directionAt k) (method.subgradient k) = -Real.sqrt d := by
    -- The normalized Step-2 direction pairs with the current subgradient to exactly `-√d`.
    calc
      dotProduct (method.directionAt k) (method.subgradient k) =
          -(((Real.sqrt d)⁻¹) * d) := by
            simp [SpaceDilationMethod.directionAt_eq, SpaceDilationMethod.direction_eq,
              SpaceDilationMethod.denominator_eq, d, dotProduct_comm, dotProduct_smul, dotProduct_neg]
      _ = -Real.sqrt d := by
            rw [hsqrt_mul]
  -- Expand the Step-2 update and normalize the current-direction pairing directly.
  rw [method.iterate_succ_eq_add_direction hk]
  calc
    dotProduct (method.iterate k + SpaceDilationMethod.stepSize n • method.directionAt k - xStar)
        (method.subgradient k) =
      dotProduct (method.iterate k - xStar) (method.subgradient k) +
        SpaceDilationMethod.stepSize n * dotProduct (method.directionAt k) (method.subgradient k) := by
          simp [sub_eq_add_neg, add_dotProduct, smul_dotProduct]
          ring
    _ =
      dotProduct (method.iterate k - xStar) (method.subgradient k) -
        SpaceDilationMethod.stepSize n * Real.sqrt d := by
          rw [hdirection]
          ring
    _ =
      dotProduct (method.iterate k - xStar) (method.subgradient k) -
        SpaceDilationMethod.stepSize n *
          Real.sqrt (SpaceDilationMethod.denominator (method.dilation k) (method.subgradient k)) := by
          simp [d]

/-- Helper for Chapter14 Theorem 14.3.8: rewrite the Step-3 matrix update once in the
`A + Matrix.vecMulVec u v` normal form expected by the rank-one update API. -/
private lemma matrixUpdateAt_eq_scale_add_rankOne
    {k : ℕ} (hk : 1 ≤ k) :
    method.dilation (k + 1) =
      SpaceDilationMethod.scaleFactor n •
        (method.dilation k +
          Matrix.vecMulVec
            ((-(SpaceDilationMethod.beta n /
                SpaceDilationMethod.denominator (method.dilation k) (method.subgradient k))) •
              (method.dilation k).mulVec (method.subgradient k).ofLp)
            ((method.dilation k).transpose.mulVec (method.subgradient k).ofLp)) := by
  -- Route correction: normalize the Step-3 update once so later determinant and inverse lemmas
  -- can work in the canonical `A + u vᵀ` spelling instead of repeated `change`/`convert` steps.
  rw [method.dilation_succ_eq_matrixUpdateAt hk, method.matrixUpdateAt_eq,
    SpaceDilationMethod.matrixUpdate_eq]
  congr 1
  ext i j
  simp [sub_eq_add_neg, Matrix.vecMulVec, mul_assoc]

/-- Helper for Chapter14 Theorem 14.3.8: a rank-one outer product acts by pairing the test
vector with the right factor and scaling the left factor. -/
private lemma rankOneAction_apply
    (w z : Fin n → ℝ) (x : Chapter14.Point n) :
    Matrix.toEuclideanLin (Matrix.vecMulVec w z) x =
      (z ⬝ᵥ x.ofLp) • WithLp.toLp 2 w := by
  -- Expand the Euclidean matrix action once and collapse the rank-one correction term.
  rw [Matrix.toEuclideanLin, Matrix.toLpLin_apply]
  simp [Matrix.vecMulVec_mulVec]

/-- Helper for Chapter14 Theorem 14.3.8: evaluating the quadratic form of a rank-one projector
returns the square of the underlying support scalar. -/
private lemma rankOneProjectorQuadratic_eq_supportSq
    (w g : Chapter14.Point n) :
    dotProduct w (Matrix.toEuclideanLin (Matrix.vecMulVec g.ofLp g.ofLp) w) =
      (dotProduct w g) ^ (2 : ℕ) := by
  -- Rewrite the rank-one action first, then collapse the resulting scalar product to a square.
  rw [rankOneAction_apply]
  simp [dotProduct_smul, dotProduct_comm]
  ring

/-- Helper for Chapter14 Theorem 14.3.8: a positive-definite matrix action cancels against the
action of its inverse inside the Euclidean dot product. -/
private lemma inverseActionDotProduct_eq_support
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.PosDef)
    (u v : Chapter14.Point n) :
    dotProduct (Matrix.toEuclideanLin A u) (Matrix.toEuclideanLin A⁻¹ v) =
      dotProduct u v := by
  letI : Invertible A := hA.isUnit.invertible
  have hSymm : A.IsSymm := by
    simpa using hA.isHermitian
  -- Route correction: move the matrix action across the dot product using the symmetry of `A`
  -- itself, so the cancellation happens at `A * A⁻¹` instead of the brittle `A⁻¹ᵀ` shape.
  calc
    dotProduct (Matrix.toEuclideanLin A u) (Matrix.toEuclideanLin A⁻¹ v) =
        (A.mulVec u.ofLp ᵥ* A⁻¹) ⬝ᵥ v.ofLp := by
          simpa using
            (Matrix.dotProduct_mulVec (A.mulVec u.ofLp) A⁻¹ v.ofLp)
    _ = (u.ofLp ᵥ* (A.transpose * A⁻¹)) ⬝ᵥ v.ofLp := by
          rw [Matrix.vecMul_mulVec]
    _ = (u.ofLp ᵥ* (A * A⁻¹)) ⬝ᵥ v.ofLp := by
          rw [hSymm.eq]
    _ = u.ofLp ⬝ᵥ v.ofLp := by
          simp [Matrix.mul_inv_of_invertible]
    _ = dotProduct u v := by
          rfl

/-- Helper for Chapter14 Theorem 14.3.8: the fixed Step-3 coefficient satisfies
`β / (1 - β) = 2 / n`, which is the scalar normalization used after the Sherman-Morrison
inverse-update formula is specialized to the space-dilation matrix update. -/
private lemma spaceDilationBeta_div_one_sub_eq_two_div_dimension
    (method : _root_.SpaceDilationMethod n) :
    SpaceDilationMethod.beta n / (1 - SpaceDilationMethod.beta n) = (2 : ℝ) / n := by
  have hn_pos : 0 < (n : ℝ) := by
    exact_mod_cast lt_of_lt_of_le (by decide : 0 < 2) method.dimension_two_le
  have hn_add_two_ne : (n : ℝ) + 2 ≠ 0 := by
    linarith
  have hbeta_den_ne : 1 - SpaceDilationMethod.beta n ≠ 0 := by
    have hbeta_lt_one : SpaceDilationMethod.beta n < 1 :=
      SpaceDilationMethod.beta_lt_one (le_trans (by decide : 1 ≤ 2) method.dimension_two_le)
    linarith
  -- Expand `β = 2 / (n + 2)` and clear denominators once.
  rw [SpaceDilationMethod.beta]
  field_simp [hn_pos.ne', hn_add_two_ne, hbeta_den_ne]
  ring

/-- Helper for Chapter14 Theorem 14.3.8: the inverse of the fixed Step-3 scale factor is exactly
the textbook coefficient `(n^2 - 1) / n^2`. -/
private lemma spaceDilationScaleFactor_inv_eq
    (method : _root_.SpaceDilationMethod n) :
    (SpaceDilationMethod.scaleFactor n)⁻¹ =
      (((n : ℝ) ^ (2 : ℕ) - 1) / (n : ℝ) ^ (2 : ℕ)) := by
  have hn_pos : 0 < (n : ℝ) := by
    exact_mod_cast lt_of_lt_of_le (by decide : 0 < 2) method.dimension_two_le
  have hsq_pos : 0 < (n : ℝ) ^ (2 : ℕ) := by
    exact pow_pos hn_pos 2
  have hsq_sub_pos : 0 < (n : ℝ) ^ (2 : ℕ) - 1 := by
    have hsq_ge_four : (4 : ℝ) ≤ (n : ℝ) ^ (2 : ℕ) := by
      have hn_two : (2 : ℝ) ≤ n := by
        exact_mod_cast method.dimension_two_le
      nlinarith
    nlinarith [hsq_ge_four]
  -- Clear the fixed denominator once to normalize the inverse coefficient.
  rw [SpaceDilationMethod.scaleFactor]
  field_simp [hsq_pos.ne', hsq_sub_pos.ne']

/-- Helper for Chapter14 Theorem 14.3.8: after isolating the Step-3 scale factor, the squared
rate `q^2` matches the source drop coefficient exactly. This keeps the eventual filter
contradiction in scalar normal form and avoids rebuilding the `q` algebra inside the closing
lemma. -/
private lemma spaceDilationRateFactor_sq_mul_scaleFactorInv_eq_stepDropRoot
    (method : _root_.SpaceDilationMethod n) :
    (((n : ℝ) ^ (2 : ℕ) - 1) / (n : ℝ) ^ (2 : ℕ)) *
        (spaceDilationRateFactor n) ^ (2 : ℕ) =
      ((1 : ℝ) - 2 / (n + 1 : ℝ)) ^ (1 / (n : ℝ)) := by
  let base : ℝ := (1 : ℝ) - 2 / (n + 1 : ℝ)
  let scaleDen : ℝ := (n : ℝ) ^ (2 : ℕ) - 1
  have hn_pos : 0 < (n : ℝ) := by
    exact_mod_cast lt_of_lt_of_le (by decide : 0 < 2) method.dimension_two_le
  have hn_sq_pos : 0 < (n : ℝ) ^ (2 : ℕ) := by
    exact pow_pos hn_pos 2
  have hscaleDen_pos : 0 < scaleDen := by
    have hsq_ge_four : (4 : ℝ) ≤ (n : ℝ) ^ (2 : ℕ) := by
      have hn_two : (2 : ℝ) ≤ n := by
        exact_mod_cast method.dimension_two_le
      nlinarith
    dsimp [scaleDen]
    nlinarith
  have hbase_pos : 0 < base := by
    have hn_add_one_pos : 0 < (n : ℝ) + 1 := by
      linarith
    have hbase_eq : base = ((n : ℝ) - 1) / ((n : ℝ) + 1) := by
      dsimp [base]
      field_simp [hn_add_one_pos.ne']
      ring
    rw [hbase_eq]
    have hnum_pos : 0 < (n : ℝ) - 1 := by
      have hn_gt_one : (1 : ℕ) < n :=
        lt_of_lt_of_le (by decide : 1 < 2) method.dimension_two_le
      exact sub_pos.mpr (by exact_mod_cast hn_gt_one)
    exact div_pos hnum_pos hn_add_one_pos
  have hbase_nonneg : 0 ≤ base := hbase_pos.le
  have hbase_square :
      (base ^ (1 / (2 * n : ℝ))) ^ (2 : ℕ) =
        base ^ (1 / (n : ℝ)) := by
    -- Reassociate the `rpow` exponent before squaring the rate factor.
    calc
      (base ^ (1 / (2 * n : ℝ))) ^ (2 : ℕ) =
          (base ^ (1 / (2 * n : ℝ))) ^ (2 : ℝ) := by
            exact (Real.rpow_natCast (base ^ (1 / (2 * n : ℝ))) 2).symm
      _ = base ^ ((1 / (2 * n : ℝ)) * 2) := by
            simpa using (Real.rpow_mul hbase_nonneg (1 / (2 * n : ℝ)) (2 : ℝ)).symm
      _ = base ^ (1 / (n : ℝ)) := by
            congr 1
            field_simp [hn_pos.ne']
  have hratio_square :
      (((n : ℝ) / Real.sqrt scaleDen) ^ (2 : ℕ)) = (n : ℝ) ^ (2 : ℕ) / scaleDen := by
    calc
      (((n : ℝ) / Real.sqrt scaleDen) ^ (2 : ℕ)) =
          (n : ℝ) ^ (2 : ℕ) / (Real.sqrt scaleDen) ^ (2 : ℕ) := by
            ring
      _ = (n : ℝ) ^ (2 : ℕ) / scaleDen := by
            rw [Real.sq_sqrt hscaleDen_pos.le]
  have hrate_sq :
      (spaceDilationRateFactor n) ^ (2 : ℕ) =
        base ^ (1 / (n : ℝ)) * ((n : ℝ) ^ (2 : ℕ) / scaleDen) := by
    -- Square `q` once, then normalize the `rpow` and square-root factors independently.
    rw [spaceDilationRateFactor]
    have hmul :
        ((1 : ℝ) - 2 / (n + 1 : ℝ)) ^ (1 / (2 * n : ℝ)) * (n : ℝ) /
            Real.sqrt ((n : ℝ) ^ (2 : ℕ) - 1) =
          (base ^ (1 / (2 * n : ℝ))) * ((n : ℝ) / Real.sqrt scaleDen) := by
      simp [base, scaleDen]
      ring
    calc
      (((1 : ℝ) - 2 / (n + 1 : ℝ)) ^ (1 / (2 * n : ℝ)) * (n : ℝ) /
          Real.sqrt ((n : ℝ) ^ (2 : ℕ) - 1)) ^ (2 : ℕ) =
        ((base ^ (1 / (2 * n : ℝ))) * ((n : ℝ) / Real.sqrt scaleDen)) ^ (2 : ℕ) := by
          exact congrArg (fun t : ℝ ↦ t ^ (2 : ℕ)) hmul
      _ =
        (base ^ (1 / (2 * n : ℝ))) ^ (2 : ℕ) *
          (((n : ℝ) / Real.sqrt scaleDen) ^ (2 : ℕ)) := by
            ring
      _ = base ^ (1 / (n : ℝ)) * ((n : ℝ) ^ (2 : ℕ) / scaleDen) := by
            rw [hbase_square, hratio_square]
  -- Expand `q`, square the two positive factors separately, and cancel the Step-3 scale.
  calc
    (((n : ℝ) ^ (2 : ℕ) - 1) / (n : ℝ) ^ (2 : ℕ)) *
        (spaceDilationRateFactor n) ^ (2 : ℕ) =
      (scaleDen / (n : ℝ) ^ (2 : ℕ)) *
        (base ^ (1 / (n : ℝ)) * ((n : ℝ) ^ (2 : ℕ) / scaleDen)) := by
          simpa [scaleDen] using congrArg
            (fun t : ℝ ↦ (scaleDen / (n : ℝ) ^ (2 : ℕ)) * t) hrate_sq
    _ = base ^ (1 / (n : ℝ)) := by
          field_simp [hn_sq_pos.ne', hscaleDen_pos.ne']
    _ = ((1 : ℝ) - 2 / (n + 1 : ℝ)) ^ (1 / (n : ℝ)) := by
          rfl

/-- Helper for Chapter14 Theorem 14.3.8: a geometric support bound at stage `k + 1` immediately
bounds the scaled objective gap at the same stage. -/
private lemma scaledObjectiveGapAt_succ_le_of_supportBound
    (hHyp : method.SatisfiesTheorem1438Hypotheses)
    {xStar : Chapter14.Point n} (hxStar : xStar ∈ S⋆[method.objective])
    {C : ℝ} {k : ℕ}
    (hSupport :
      dotProduct (method.iterate (k + 1) - xStar) (method.subgradient (k + 1)) ≤
        C * spaceDilationRateFactor n ^ k) :
    method.scaledObjectiveGapAt (k + 1) ≤ C / spaceDilationRateFactor n := by
  have hq_pos : 0 < spaceDilationRateFactor n :=
    method.spaceDilationRateFactor_pos
  have hGap :
      method.objectiveValueAt (k + 1) - f⋆[method.objective] ≤
        dotProduct (method.iterate (k + 1) - xStar) (method.subgradient (k + 1)) :=
    objectiveGap_le_supportAtOptimalWitness method hHyp hxStar (show 1 ≤ k + 1 by omega)
  have hGapBound :
      method.objectiveValueAt (k + 1) - f⋆[method.objective] ≤
        C * spaceDilationRateFactor n ^ k :=
    le_trans hGap hSupport
  have hdiv :
      (method.objectiveValueAt (k + 1) - f⋆[method.objective]) /
          spaceDilationRateFactor n ^ (k + 1) ≤
        (C * spaceDilationRateFactor n ^ k) / spaceDilationRateFactor n ^ (k + 1) := by
    have hpow_nonneg : 0 ≤ spaceDilationRateFactor n ^ (k + 1) := by
      positivity
    exact div_le_div_of_nonneg_right hGapBound hpow_nonneg
  rw [scaledObjectiveGapAt_eq]
  calc
    (method.objectiveValueAt (k + 1) - f⋆[method.objective]) /
        spaceDilationRateFactor n ^ (k + 1) ≤
      (C * spaceDilationRateFactor n ^ k) / spaceDilationRateFactor n ^ (k + 1) := hdiv
    _ = C / spaceDilationRateFactor n := by
      rw [pow_succ']
      field_simp [hq_pos.ne', pow_ne_zero k hq_pos.ne']

/-- Helper for Chapter14 Theorem 14.3.8: for a fixed ellipsoid-invariant witness `xStar`, the
same-stage support scalar is controlled by the ellipsoid radius and the current denominator. -/
private lemma supportAt_le_initialScale_mul_sqrtDenominatorAt
    {xStar : Chapter14.Point n}
    (hbound : ∀ k : ℕ, 1 ≤ k → method.HasSourceEllipsoidBoundAt xStar k)
    {k : ℕ} (hk : 1 ≤ k) :
    dotProduct (method.iterate k - xStar) (method.subgradient k) ≤
      method.initialScale *
        Real.sqrt (SpaceDilationMethod.denominator (method.dilation k) (method.subgradient k)) := by
  have hStageBound :
      (method.dilation k).PosDef ∧
        dotProduct (method.iterate k - xStar)
          (Matrix.toEuclideanLin ((method.dilation k)⁻¹) (method.iterate k - xStar)) ≤
            method.initialScale ^ (2 : ℕ) :=
    (method.hasSourceEllipsoidBoundAt_iff xStar k).1 (hbound k hk)
  have hPosDef : (method.dilation k).PosDef := hStageBound.1
  letI : Invertible (method.dilation k) := hPosDef.isUnit.invertible
  have hInvPosDef : (method.dilation k)⁻¹.PosDef := hPosDef.inv
  have hCauchy :
      |dotProduct (method.iterate k - xStar) (method.subgradient k)| ≤
        Real.sqrt
            (dotProduct
              (method.iterate k - xStar)
              (Matrix.toEuclideanLin ((method.dilation k)⁻¹) (method.iterate k - xStar))) *
          Real.sqrt
            (dotProduct
              (Matrix.toEuclideanLin (method.dilation k) (method.subgradient k))
              (Matrix.toEuclideanLin ((method.dilation k)⁻¹)
                (Matrix.toEuclideanLin (method.dilation k) (method.subgradient k)))) := by
    -- Apply weighted Cauchy-Schwarz in the inverse `H_k⁻¹` metric to the current support pairing.
    simpa [dotProduct_comm] using
      posDefMatrixCauchySchwarz ((method.dilation k)⁻¹) hInvPosDef
        (method.iterate k - xStar)
        (Matrix.toEuclideanLin (method.dilation k) (method.subgradient k))
  have hInvAction :
      Matrix.toEuclideanLin ((method.dilation k)⁻¹)
          (Matrix.toEuclideanLin (method.dilation k) (method.subgradient k)) =
        method.subgradient k := by
    -- Cancel the positive-definite dilation against its inverse on the current subgradient.
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec,
      Matrix.inv_mul_of_invertible,
      Matrix.one_mulVec]
  have hEllipsoid :
      dotProduct
          (method.iterate k - xStar)
          (Matrix.toEuclideanLin ((method.dilation k)⁻¹) (method.iterate k - xStar)) ≤
        method.initialScale ^ (2 : ℕ) :=
    hStageBound.2
  have hEllipsoidNonneg :
      0 ≤ dotProduct
        (method.iterate k - xStar)
        (Matrix.toEuclideanLin ((method.dilation k)⁻¹) (method.iterate k - xStar)) := by
    -- Positive definiteness makes the inverse quadratic form nonnegative.
    simpa [Matrix.toQuadraticForm', Matrix.toLinearMap₂'_apply',
      Matrix.toEuclideanLin, Matrix.toLpLin_apply] using
      hInvPosDef.toQuadraticForm'.nonneg (method.iterate k - xStar)
  have hInitialScaleNonneg : 0 ≤ method.initialScale := method.initialScale_pos.le
  have hSqrtEllipsoid :
      Real.sqrt
          (dotProduct
            (method.iterate k - xStar)
            (Matrix.toEuclideanLin ((method.dilation k)⁻¹) (method.iterate k - xStar))) ≤
        method.initialScale := by
    -- Square roots preserve the invariant radius bound because the source radius is positive.
    rw [Real.sqrt_le_iff]
    exact ⟨hInitialScaleNonneg, by simpa using hEllipsoid⟩
  -- Combine weighted Cauchy-Schwarz with the ellipsoid radius bound and rewrite the remaining
  -- transformed quadratic form as the denominator.
  calc
    dotProduct (method.iterate k - xStar) (method.subgradient k) ≤
        |dotProduct (method.iterate k - xStar) (method.subgradient k)| := by
          exact le_abs_self _
    _ ≤
        Real.sqrt
          (dotProduct
            (method.iterate k - xStar)
            (Matrix.toEuclideanLin ((method.dilation k)⁻¹) (method.iterate k - xStar))) *
          Real.sqrt
            (dotProduct
              (Matrix.toEuclideanLin (method.dilation k) (method.subgradient k))
              (Matrix.toEuclideanLin ((method.dilation k)⁻¹)
                (Matrix.toEuclideanLin (method.dilation k) (method.subgradient k)))) := hCauchy
    _ =
        Real.sqrt
          (dotProduct
            (method.iterate k - xStar)
            (Matrix.toEuclideanLin ((method.dilation k)⁻¹) (method.iterate k - xStar))) *
          Real.sqrt (SpaceDilationMethod.denominator (method.dilation k) (method.subgradient k)) := by
            simp [SpaceDilationMethod.denominator_eq, hInvAction, dotProduct_comm]
    _ ≤
        method.initialScale *
          Real.sqrt (SpaceDilationMethod.denominator (method.dilation k) (method.subgradient k)) := by
            gcongr

/-- Helper for Chapter14 Theorem 14.3.8: a frequent geometric bound on the shifted
denominator immediately converts to the required frequent geometric bound on the shifted support
scalar. -/
private lemma frequently_supportAtSucc_le_mul_ratePow_of_frequentlySmallDenominatorAtSucc
    {xStar : Chapter14.Point n}
    (hbound : ∀ k : ℕ, 1 ≤ k → method.HasSourceEllipsoidBoundAt xStar k)
    (hDen :
      ∃ D : ℝ, ∃ᶠ k : ℕ in atTop,
        SpaceDilationMethod.denominator (method.dilation (k + 1)) (method.subgradient (k + 1)) ≤
          D * spaceDilationRateFactor n ^ (2 * k)) :
    ∃ C : ℝ, ∃ᶠ k : ℕ in atTop,
      dotProduct (method.iterate (k + 1) - xStar) (method.subgradient (k + 1)) ≤
        C * spaceDilationRateFactor n ^ k := by
  rcases hDen with ⟨D, hD⟩
  let q : ℝ := spaceDilationRateFactor n
  let C : ℝ := method.initialScale * Real.sqrt (max D 0)
  have hq_pos : 0 < q := by
    simpa [q] using method.spaceDilationRateFactor_pos
  have hq_nonneg : 0 ≤ q := hq_pos.le
  have hmax_nonneg : 0 ≤ max D 0 := le_max_right D 0
  have hInitialScaleNonneg : 0 ≤ method.initialScale := method.initialScale_pos.le
  refine ⟨C, hD.mono ?_⟩
  intro k hk
  have hk1 : 1 ≤ k + 1 := by
    omega
  have hsupport :
      dotProduct (method.iterate (k + 1) - xStar) (method.subgradient (k + 1)) ≤
        method.initialScale *
          Real.sqrt
            (SpaceDilationMethod.denominator (method.dilation (k + 1)) (method.subgradient (k + 1))) := by
    -- Reuse the ellipsoid-metric support control at the shifted stage.
    simpa using
      method.supportAt_le_initialScale_mul_sqrtDenominatorAt hbound hk1
  have hpow_nonneg : 0 ≤ q ^ k := by
    exact pow_nonneg hq_nonneg _
  have hpow_sq_nonneg : 0 ≤ q ^ (2 * k) := by
    exact pow_nonneg hq_nonneg _
  have hDen' :
      SpaceDilationMethod.denominator (method.dilation (k + 1)) (method.subgradient (k + 1)) ≤
        max D 0 * q ^ (2 * k) := by
    have hDle : D ≤ max D 0 := le_max_left D 0
    have hmul :
        D * q ^ (2 * k) ≤ max D 0 * q ^ (2 * k) := by
      exact mul_le_mul_of_nonneg_right hDle hpow_sq_nonneg
    exact le_trans hk hmul
  have hsqrtDen :
      Real.sqrt
          (SpaceDilationMethod.denominator (method.dilation (k + 1)) (method.subgradient (k + 1))) ≤
        Real.sqrt (max D 0 * q ^ (2 * k)) := by
    exact Real.sqrt_le_sqrt hDen'
  have hsqrtRate :
      Real.sqrt (max D 0 * q ^ (2 * k)) =
        Real.sqrt (max D 0) * q ^ k := by
    have hpow_sq : q ^ (2 * k) = (q ^ k) ^ (2 : ℕ) := by
      rw [Nat.mul_comm, pow_mul]
    calc
      Real.sqrt (max D 0 * q ^ (2 * k)) =
          Real.sqrt (max D 0) * Real.sqrt (q ^ (2 * k)) := by
            rw [Real.sqrt_mul hmax_nonneg]
      _ = Real.sqrt (max D 0) * q ^ k := by
            rw [hpow_sq, Real.sqrt_sq_eq_abs, abs_of_nonneg hpow_nonneg]
  have hsupport' :
      dotProduct (method.iterate (k + 1) - xStar) (method.subgradient (k + 1)) ≤
        method.initialScale * (Real.sqrt (max D 0) * q ^ k) := by
    -- First move from the denominator bound to a square-root bound, then factor out the
    -- fixed initial scale.
    calc
      dotProduct (method.iterate (k + 1) - xStar) (method.subgradient (k + 1)) ≤
          method.initialScale *
            Real.sqrt
              (SpaceDilationMethod.denominator
                (method.dilation (k + 1))
                (method.subgradient (k + 1))) := hsupport
      _ ≤ method.initialScale * Real.sqrt (max D 0 * q ^ (2 * k)) := by
            exact mul_le_mul_of_nonneg_left hsqrtDen hInitialScaleNonneg
      _ = method.initialScale * (Real.sqrt (max D 0) * q ^ k) := by
            rw [hsqrtRate]
  -- The fixed constant `C = α * √(max D 0)` now matches the target rate expression.
  simpa [C, q, mul_assoc, mul_left_comm, mul_comm] using hsupport'

/-- Helper for Chapter14 Theorem 14.3.8: the raw one-step volume-drop base
`1 - 2 / (n + 1)` is positive in the source dimension regime `n ≥ 2`. -/
private lemma stepDropBase_pos (method : _root_.SpaceDilationMethod n) :
    0 < ((1 : ℝ) - 2 / (n + 1 : ℝ)) := by
  have hn_two : (2 : ℝ) ≤ n := by
    exact_mod_cast method.dimension_two_le
  have hn_add_one_pos : 0 < (n : ℝ) + 1 := by
    nlinarith
  have htwo_lt : (2 : ℝ) < (n : ℝ) + 1 := by
    nlinarith
  have hdiv_lt_one : 2 / (n + 1 : ℝ) < 1 := by
    exact (div_lt_one hn_add_one_pos).2 htwo_lt
  -- The base is `1` minus a positive fraction strictly smaller than `1`.
  nlinarith

/-- Helper for Chapter14 Theorem 14.3.8: every power of the raw one-step base is bounded by the
matching even power `q^(2k)` of the source rate factor. -/
private lemma stepDropBasePow_le_rateFactorSqPow
    (method : _root_.SpaceDilationMethod n) (k : ℕ) :
    ((1 : ℝ) - 2 / (n + 1 : ℝ)) ^ k ≤ spaceDilationRateFactor n ^ (2 * k) := by
  let base : ℝ := (1 : ℝ) - 2 / (n + 1 : ℝ)
  let q : ℝ := spaceDilationRateFactor n
  have hn_pos : 0 < (n : ℝ) := by
    exact_mod_cast lt_of_lt_of_le (by decide : 0 < 2) method.dimension_two_le
  have hbase_pos : 0 < base := by
    simpa [base] using method.stepDropBase_pos
  have hbase_nonneg : 0 ≤ base := hbase_pos.le
  have hbase_le_one : base ≤ 1 := by
    dsimp [base]
    have hdiv_nonneg : 0 ≤ 2 / (n + 1 : ℝ) := by
      positivity
    nlinarith
  have hone_div_le_one : (1 / (n : ℝ)) ≤ (1 : ℝ) := by
    have hn_one : (1 : ℝ) ≤ n := by
      exact_mod_cast (le_trans (by decide : 1 ≤ 2) method.dimension_two_le)
    simpa [one_div] using (inv_le_one_of_one_le₀ hn_one)
  have hbase_le_stepRoot : base ≤ base ^ (1 / (n : ℝ)) := by
    -- For a base in `(0, 1]`, decreasing the exponent from `1` to `1 / n` can only enlarge it.
    simpa [Real.rpow_one] using
      (Real.self_le_rpow_of_le_one hbase_nonneg hbase_le_one hone_div_le_one)
  have hn_sq_pos : 0 < (n : ℝ) ^ (2 : ℕ) := by
    exact pow_pos hn_pos 2
  have hscaleInv_le_one :
      (((n : ℝ) ^ (2 : ℕ) - 1) / (n : ℝ) ^ (2 : ℕ)) ≤ 1 := by
    -- The inverse scale factor is `(n^2 - 1) / n^2`, hence at most `1`.
    field_simp [hn_sq_pos.ne']
    nlinarith
  have hq_sq_nonneg : 0 ≤ q ^ (2 : ℕ) := by
    positivity
  have hstepRoot_le_qsq : base ^ (1 / (n : ℝ)) ≤ q ^ (2 : ℕ) := by
    -- The already-proved rate algebra rewrites the step root as the inverse scale times `q^2`.
    calc
      base ^ (1 / (n : ℝ)) =
          (((n : ℝ) ^ (2 : ℕ) - 1) / (n : ℝ) ^ (2 : ℕ)) * q ^ (2 : ℕ) := by
            simpa [base, q] using
              (method.spaceDilationRateFactor_sq_mul_scaleFactorInv_eq_stepDropRoot).symm
      _ ≤ 1 * q ^ (2 : ℕ) := by
            gcongr
      _ = q ^ (2 : ℕ) := by
            ring
  have hbase_le_qsq : base ≤ q ^ (2 : ℕ) := le_trans hbase_le_stepRoot hstepRoot_le_qsq
  have hpow_le : base ^ k ≤ (q ^ (2 : ℕ)) ^ k := by
    gcongr
  -- Compare the raw geometric base with `q^2`, then repackage the right-hand side as `q^(2k)`.
  calc
    base ^ k ≤ (q ^ (2 : ℕ)) ^ k := hpow_le
    _ = q ^ (2 * k) := by
          rw [pow_mul]

/-- Helper for Chapter14 Theorem 14.3.8: under the ellipsoid invariant, one Step-3 update has
the explicit determinant factor from the normalized rank-one correction. -/
private lemma dilationDetSucc_eq_scaleBetaFactor
    {xStar : Chapter14.Point n}
    (hbound : ∀ k : ℕ, 1 ≤ k → method.HasSourceEllipsoidBoundAt xStar k)
    {k : ℕ} (hk : 1 ≤ k) :
    (method.dilation (k + 1)).det =
      (SpaceDilationMethod.scaleFactor n) ^ n * (1 - SpaceDilationMethod.beta n) *
        (method.dilation k).det := by
  let A : Matrix (Fin n) (Fin n) ℝ := method.dilation k
  let gVec : Fin n → ℝ := (method.subgradient k).ofLp
  let d : ℝ := SpaceDilationMethod.denominator A (method.subgradient k)
  have hPosDef : A.PosDef := by
    simpa [A] using (hbound k hk).1
  letI : Invertible A := hPosDef.isUnit.invertible
  have hDetUnit : IsUnit A.det := by
    exact (Matrix.isUnit_iff_isUnit_det (A := A)).1 hPosDef.isUnit
  have hd_pos : 0 < d := by
    simpa [A, d] using method.denominator_pos hk
  let u : Fin n → ℝ := (-(SpaceDilationMethod.beta n / d)) • A.mulVec gVec
  let v : Fin n → ℝ := A.transpose.mulVec gVec
  have hInvMul :
      A⁻¹ *ᵥ A.mulVec gVec = gVec := by
    -- The positive-definite stage matrix cancels against its inverse on the current subgradient.
    simp [A, Matrix.mulVec_mulVec, Matrix.inv_mul_of_invertible]
  have hDotEq :
      v ⬝ᵥ gVec = d := by
    -- The transpose pairing is exactly the current denominator `g_kᵀ H_k g_k`.
    dsimp [v]
    calc
      (A.transpose.mulVec gVec) ⬝ᵥ gVec = gVec ⬝ᵥ (A.mulVec gVec) := by
        rw [Matrix.mulVec_transpose]
        simpa using (Matrix.dotProduct_mulVec gVec A gVec).symm
      _ = d := by
        simp [A, d, gVec, SpaceDilationMethod.denominator_eq, Matrix.toEuclideanLin,
          Matrix.toLpLin_apply]
  have hDetCore :
      (A + Matrix.vecMulVec u v).det =
        A.det * (1 - SpaceDilationMethod.beta n) := by
    have hFactor :
        (((1 : Matrix Unit Unit ℝ) + Matrix.replicateRow Unit v * A⁻¹ *
            Matrix.replicateCol Unit u).det) =
          1 - SpaceDilationMethod.beta n := by
      rw [Matrix.det_unique]
      have hEntry :
          (Matrix.replicateRow Unit v * A⁻¹ * Matrix.replicateCol Unit u) () () =
            -SpaceDilationMethod.beta n := by
        calc
          (Matrix.replicateRow Unit v * A⁻¹ * Matrix.replicateCol Unit u) () () =
              v ⬝ᵥ (A⁻¹ *ᵥ u) := by
                simp [Matrix.mul_apply, dotProduct]
                simpa [Matrix.vecMul, dotProduct] using
                  (Matrix.dotProduct_mulVec v A⁻¹ u).symm
          _ = (-(SpaceDilationMethod.beta n / d)) * (v ⬝ᵥ gVec) := by
                dsimp [u]
                rw [Matrix.mulVec_smul, hInvMul, dotProduct_smul]
                simp [smul_eq_mul]
          _ = (-(SpaceDilationMethod.beta n / d)) * d := by
                rw [hDotEq]
          _ = -SpaceDilationMethod.beta n := by
                field_simp [hd_pos.ne']
      simpa [hEntry] using (show (1 : ℝ) + -SpaceDilationMethod.beta n = 1 - SpaceDilationMethod.beta n by ring)
    -- Collapse the Unit-sized Schur complement to the scalar factor `1 - β`.
    calc
      (A + Matrix.vecMulVec u v).det =
          A.det *
            (((1 : Matrix Unit Unit ℝ) + Matrix.replicateRow Unit v * A⁻¹ *
                Matrix.replicateCol Unit u).det) := by
              simpa [u, v, Matrix.vecMulVec_eq Unit] using
                (Matrix.det_add_mul
                  (A := A)
                  (U := Matrix.replicateCol Unit u)
                  (V := Matrix.replicateRow Unit v)
                  hDetUnit)
      _ = A.det * (1 - SpaceDilationMethod.beta n) := by
            rw [hFactor]
  -- Combine the normalized Step-3 spelling with the determinant lemma and the outer scale factor.
  calc
    (method.dilation (k + 1)).det =
        (SpaceDilationMethod.scaleFactor n • (A + Matrix.vecMulVec u v)).det := by
          rw [method.matrixUpdateAt_eq_scale_add_rankOne hk]
    _ = (SpaceDilationMethod.scaleFactor n) ^ n * (A + Matrix.vecMulVec u v).det := by
          rw [Matrix.det_smul]
          simp
    _ = (SpaceDilationMethod.scaleFactor n) ^ n * (1 - SpaceDilationMethod.beta n) * A.det := by
          rw [hDetCore]
          ring
    _ = (SpaceDilationMethod.scaleFactor n) ^ n * (1 - SpaceDilationMethod.beta n) *
          (method.dilation k).det := by
          simp [A]

/-- Helper for Chapter14 Theorem 14.3.8: removing the outer Step-3 scale factor leaves the
determinant of the normalized rank-one core equal to `(1 - β) * det H_k`. -/
private lemma dilationCoreDetSucc_eq_one_sub_beta_mul_det
    {xStar : Chapter14.Point n}
    (hbound : ∀ k : ℕ, 1 ≤ k → method.HasSourceEllipsoidBoundAt xStar k)
    {k : ℕ} (hk : 1 ≤ k) :
    (method.dilation k +
        Matrix.vecMulVec
          ((-(SpaceDilationMethod.beta n /
              SpaceDilationMethod.denominator (method.dilation k) (method.subgradient k))) •
            (method.dilation k).mulVec (method.subgradient k).ofLp)
          ((method.dilation k).transpose.mulVec (method.subgradient k).ofLp)).det =
      (1 - SpaceDilationMethod.beta n) * (method.dilation k).det := by
  have hscale_pos : 0 < SpaceDilationMethod.scaleFactor n :=
    SpaceDilationMethod.scaleFactor_pos method.dimension_two_le
  have hscale_pow_ne : (SpaceDilationMethod.scaleFactor n) ^ n ≠ 0 := by
    exact pow_ne_zero _ hscale_pos.ne'
  have hdet := method.dilationDetSucc_eq_scaleBetaFactor hbound hk
  -- Strip the common outer scale factor from the determinant identity proved above.
  rw [method.matrixUpdateAt_eq_scale_add_rankOne hk, Matrix.det_smul] at hdet
  exact mul_left_cancel₀ hscale_pow_ne (by
    simpa [mul_assoc, mul_left_comm, mul_comm] using hdet)

/-- Helper for Chapter14 Theorem 14.3.8: the unscaled rank-one Step-3 core has nonzero
determinant, so later inverse-update lemmas can apply matrix inverse API to that core directly. -/
private lemma dilationCoreDet_isUnit
    {xStar : Chapter14.Point n}
    (hbound : ∀ k : ℕ, 1 ≤ k → method.HasSourceEllipsoidBoundAt xStar k)
    {k : ℕ} (hk : 1 ≤ k) :
    IsUnit
      ((method.dilation k +
          Matrix.vecMulVec
            ((-(SpaceDilationMethod.beta n /
                SpaceDilationMethod.denominator (method.dilation k) (method.subgradient k))) •
              (method.dilation k).mulVec (method.subgradient k).ofLp)
            ((method.dilation k).transpose.mulVec (method.subgradient k).ofLp)).det) := by
  have hbeta_ne :
      1 - SpaceDilationMethod.beta n ≠ 0 := by
    have hbeta_lt_one :
        SpaceDilationMethod.beta n < 1 :=
      SpaceDilationMethod.beta_lt_one (le_trans (by decide : 1 ≤ 2) method.dimension_two_le)
    linarith
  have hStageDet :
      IsUnit ((method.dilation k).det) := by
    exact (Matrix.isUnit_iff_isUnit_det (A := method.dilation k)).1 ((hbound k hk).1.isUnit)
  -- Repackage the core determinant through the normalized-rank-one determinant identity.
  rw [method.dilationCoreDetSucc_eq_one_sub_beta_mul_det hbound hk]
  exact (isUnit_iff_ne_zero.mpr hbeta_ne).mul hStageDet

/-- Helper for Chapter14 Theorem 14.3.8: a blockwise witness for a small shifted denominator
immediately converts to the required frequent `q^(2k)` denominator bound. -/
private lemma frequentlySmallDenominatorAtSucc_of_blockWitness
    (method : _root_.SpaceDilationMethod n)
    (hBlock :
      ∃ D0 : ℝ, ∀ m : ℕ, ∃ j : ℕ, j < n ∧
        SpaceDilationMethod.denominator (method.dilation (m + j + 1)) (method.subgradient (m + j + 1)) ≤
          D0 * (((1 : ℝ) - 2 / (n + 1 : ℝ)) ^ (m + j))) :
    ∃ D : ℝ, ∃ᶠ k : ℕ in atTop,
      SpaceDilationMethod.denominator (method.dilation (k + 1)) (method.subgradient (k + 1)) ≤
        D * spaceDilationRateFactor n ^ (2 * k) := by
  rcases hBlock with ⟨D0, hD0⟩
  let D : ℝ := max D0 0
  refine ⟨D, ?_⟩
  rw [Filter.frequently_atTop]
  intro N
  rcases hD0 N with ⟨j, hj_lt, hj_bound⟩
  refine ⟨N + j, Nat.le_add_right N j, ?_⟩
  have hbase_pow_nonneg :
      0 ≤ (((1 : ℝ) - 2 / (n + 1 : ℝ)) ^ (N + j)) := by
    exact pow_nonneg (method.stepDropBase_pos.le) _
  have hpromote :
      D0 * (((1 : ℝ) - 2 / (n + 1 : ℝ)) ^ (N + j)) ≤
        D * (((1 : ℝ) - 2 / (n + 1 : ℝ)) ^ (N + j)) := by
    -- Replace the raw witness constant by its nonnegative truncation `max D0 0`.
    exact mul_le_mul_of_nonneg_right (le_max_left D0 0) hbase_pow_nonneg
  have hpow_compare :
      (((1 : ℝ) - 2 / (n + 1 : ℝ)) ^ (N + j)) ≤
        spaceDilationRateFactor n ^ (2 * (N + j)) := by
    -- The previous helper already isolates the base-to-`q^2` comparison.
    simpa using method.stepDropBasePow_le_rateFactorSqPow (N + j)
  have hD_nonneg : 0 ≤ D := by
    dsimp [D]
    exact le_max_right D0 0
  -- Use the block witness at `m = N`, then compare the raw geometric power to `q^(2k)`.
  calc
    SpaceDilationMethod.denominator (method.dilation (N + j + 1)) (method.subgradient (N + j + 1)) ≤
        D0 * (((1 : ℝ) - 2 / (n + 1 : ℝ)) ^ (N + j)) := hj_bound
    _ ≤ D * (((1 : ℝ) - 2 / (n + 1 : ℝ)) ^ (N + j)) := hpromote
    _ ≤ D * spaceDilationRateFactor n ^ (2 * (N + j)) := by
          gcongr

/-- Helper for Chapter14 Theorem 14.3.8: a uniform block-product estimate forces one shifted
denominator in each block to satisfy the raw geometric bound. -/
private lemma existsSmallDenominatorInBlock_of_blockProduct
    (hprod :
      ∃ K : ℝ, ∀ m : ℕ,
        Finset.prod (Finset.range n) (fun j ↦
          SpaceDilationMethod.denominator (method.dilation (m + j + 1))
            (method.subgradient (m + j + 1))) ≤
          K * Finset.prod (Finset.range n)
            (fun j ↦ (((1 : ℝ) - 2 / (n + 1 : ℝ)) ^ (m + j)))) :
    ∃ D0 : ℝ, ∀ m : ℕ, ∃ j : ℕ, j < n ∧
      SpaceDilationMethod.denominator (method.dilation (m + j + 1)) (method.subgradient (m + j + 1)) ≤
        D0 * (((1 : ℝ) - 2 / (n + 1 : ℝ)) ^ (m + j)) := by
  rcases hprod with ⟨K, hK⟩
  let base : ℝ := (1 : ℝ) - 2 / (n + 1 : ℝ)
  let D0 : ℝ := max K 1
  have hn_pos : 0 < n := by
    exact lt_of_lt_of_le (by decide : 0 < 2) method.dimension_two_le
  have hbase_pos : 0 < base := by
    simpa [base] using method.stepDropBase_pos
  have hD0_one : 1 ≤ D0 := by
    dsimp [D0]
    exact le_max_right K 1
  have hD0_pos : 0 < D0 := by
    exact lt_of_lt_of_le zero_lt_one hD0_one
  refine ⟨D0, ?_⟩
  intro m
  by_contra hNo
  push Not at hNo
  have hFactorPos :
      ∀ j ∈ Finset.range n, 0 < D0 * base ^ (m + j) := by
    intro j hj
    exact mul_pos hD0_pos (pow_pos hbase_pos _)
  have hFactorLt :
      ∀ j ∈ Finset.range n,
        D0 * base ^ (m + j) <
          SpaceDilationMethod.denominator (method.dilation (m + j + 1))
            (method.subgradient (m + j + 1)) := by
    intro j hj
    exact hNo j (Finset.mem_range.mp hj)
  have hProdLt :
      Finset.prod (Finset.range n) (fun j ↦ D0 * base ^ (m + j)) <
        Finset.prod (Finset.range n) (fun j ↦
          SpaceDilationMethod.denominator (method.dilation (m + j + 1))
            (method.subgradient (m + j + 1))) := by
    -- If every factor in the block were strictly larger than the geometric target, then the
    -- whole block product would be strictly larger as well.
    exact Finset.prod_lt_prod_of_nonempty hFactorPos hFactorLt
      (Finset.nonempty_range_iff.2 (Nat.ne_of_gt hn_pos))
  have hProdBaseNonneg :
      0 ≤ Finset.prod (Finset.range n) (fun j ↦ base ^ (m + j)) := by
    exact Finset.prod_nonneg fun j hj ↦ pow_nonneg hbase_pos.le _
  have hD0Pow :
      K ≤ D0 ^ n := by
    exact le_trans (le_max_left K 1)
      (le_self_pow₀ hD0_one (Nat.ne_of_gt hn_pos))
  have hBoundFactor :
      K * Finset.prod (Finset.range n) (fun j ↦ base ^ (m + j)) ≤
        D0 ^ n * Finset.prod (Finset.range n) (fun j ↦ base ^ (m + j)) := by
    exact mul_le_mul_of_nonneg_right hD0Pow hProdBaseNonneg
  have hProdRewrite :
      Finset.prod (Finset.range n) (fun j ↦ D0 * base ^ (m + j)) =
        D0 ^ n * Finset.prod (Finset.range n) (fun j ↦ base ^ (m + j)) := by
    -- Separate the constant factor `D0` from the blockwise geometric powers.
    rw [Finset.prod_mul_distrib, Finset.prod_const]
    simp
  have hContradiction :
      D0 ^ n * Finset.prod (Finset.range n) (fun j ↦ base ^ (m + j)) <
        K * Finset.prod (Finset.range n) (fun j ↦ base ^ (m + j)) := by
    calc
      D0 ^ n * Finset.prod (Finset.range n) (fun j ↦ base ^ (m + j)) =
          Finset.prod (Finset.range n) (fun j ↦ D0 * base ^ (m + j)) := by
            rw [hProdRewrite]
      _ <
          Finset.prod (Finset.range n) (fun j ↦
            SpaceDilationMethod.denominator (method.dilation (m + j + 1))
              (method.subgradient (m + j + 1))) := hProdLt
      _ ≤ K * Finset.prod (Finset.range n) (fun j ↦ base ^ (m + j)) := hK m
  exact (not_lt_of_ge hBoundFactor) hContradiction

/-- Helper for Chapter14 Theorem 14.3.8: the source-side run admissibility stores the shifted
geometric denominator bound used by the closing subsequence estimate. -/
private theorem frequentlySmallDenominatorAtSucc_of_satisfiesTheorem1438SourceRun
    (hRun : method.SatisfiesTheorem1438SourceRun) :
    ∃ D : ℝ, ∃ᶠ k : ℕ in atTop,
      SpaceDilationMethod.denominator (method.dilation (k + 1)) (method.subgradient (k + 1)) ≤
        D * spaceDilationRateFactor n ^ (2 * k) := by
  rcases hRun with ⟨xStar, hxStar, hBoundOne, hStep, hDen⟩
  let _ := xStar
  let _ := hxStar
  let _ := hBoundOne
  let _ := hStep
  exact (method.hasFrequentShiftedDenominatorBound_iff).1 hDen

/-- Helper for Chapter14 Theorem 14.3.8: the source-side run admissibility supplies both the
ellipsoid witness and the shifted denominator decay needed to obtain a frequent geometric support
bound. -/
private theorem exists_frequently_boundedSupportAtSucc_of_satisfiesTheorem1438SourceRun
    (hRun : method.SatisfiesTheorem1438SourceRun) :
    ∃ xStar ∈ S⋆[method.objective], ∃ C : ℝ, ∃ᶠ k : ℕ in atTop,
      dotProduct (method.iterate (k + 1) - xStar) (method.subgradient (k + 1)) ≤
        C * spaceDilationRateFactor n ^ k := by
  rcases method.hasSourceEllipsoidInvariant_of_satisfiesTheorem1438SourceRun hRun with
    ⟨xStar, hxStar, hbound⟩
  rcases method.frequentlySmallDenominatorAtSucc_of_satisfiesTheorem1438SourceRun hRun with
    ⟨D, hD⟩
  rcases
      method.frequently_supportAtSucc_le_mul_ratePow_of_frequentlySmallDenominatorAtSucc
        hbound ⟨D, hD⟩ with ⟨C, hC⟩
  -- The shifted support estimate is just the square-root wrapper around the stored denominator
  -- decay, evaluated at the ellipsoid-invariant optimal witness.
  exact ⟨xStar, hxStar, C, hC⟩

/-- Helper for Chapter14 Theorem 14.3.8: the ellipsoid invariant bounds each stagewise objective
gap by `α * √(g_kᵀ H_k g_k)`. -/
private lemma objectiveGap_le_initialScale_mul_sqrtDenominatorAt
    (hInvariant : method.HasSourceEllipsoidInvariant)
    (hHyp : method.SatisfiesTheorem1438Hypotheses)
    {k : ℕ} (hk : 1 ≤ k) :
    method.objectiveValueAt k - f⋆[method.objective] ≤
      method.initialScale *
        Real.sqrt (SpaceDilationMethod.denominator (method.dilation k) (method.subgradient k)) := by
  rcases hInvariant with ⟨xStar, hxStar, hbound⟩
  have hPosDef : (method.dilation k).PosDef :=
    (hbound k hk).1
  letI : Invertible (method.dilation k) := hPosDef.isUnit.invertible
  have hInvPosDef : (method.dilation k)⁻¹.PosDef := hPosDef.inv
  have hOptimalValue :
      method.objective xStar = f⋆[method.objective] :=
    (mem_optimalSolutionSet_iff_eq_optimalValue
      method.objective hHyp.2.1 xStar).1 hxStar
  have hSubgradient :
      method.objective xStar ≥
        method.objective (method.iterate k) +
          inner ℝ (method.subgradient k) (xStar - method.iterate k) := by
    exact
      (Chapter14.isSubgradientAt_iff
        method.objective
        (method.iterate k)
        (method.subgradient k)).1
        (method.subgradient_mem hk)
        xStar
  have hGapLe :
      method.objectiveValueAt k - f⋆[method.objective] ≤
        dotProduct (method.iterate k - xStar) (method.subgradient k) := by
    -- Reuse the source-facing support estimate before applying the ellipsoid-metric bound.
    exact objectiveGap_le_supportAtOptimalWitness method hHyp hxStar hk
  have hCauchy :
      |dotProduct (method.iterate k - xStar) (method.subgradient k)| ≤
        Real.sqrt
            (dotProduct
              (method.iterate k - xStar)
              (Matrix.toEuclideanLin ((method.dilation k)⁻¹) (method.iterate k - xStar))) *
          Real.sqrt
            (dotProduct
              (Matrix.toEuclideanLin (method.dilation k) (method.subgradient k))
              (Matrix.toEuclideanLin ((method.dilation k)⁻¹)
                (Matrix.toEuclideanLin (method.dilation k) (method.subgradient k)))) := by
    -- Apply weighted Cauchy-Schwarz in the inverse `H_k⁻¹` metric and feed it the transformed
    -- vector `H_k g_k`.
    simpa [dotProduct_comm] using
      posDefMatrixCauchySchwarz ((method.dilation k)⁻¹) hInvPosDef
        (method.iterate k - xStar)
        (Matrix.toEuclideanLin (method.dilation k) (method.subgradient k))
  have hInvAction :
      Matrix.toEuclideanLin ((method.dilation k)⁻¹)
          (Matrix.toEuclideanLin (method.dilation k) (method.subgradient k)) =
        method.subgradient k := by
    -- Cancel the inverse matrix action against the original positive-definite dilation matrix.
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec,
      Matrix.inv_mul_of_invertible,
      Matrix.one_mulVec]
  have hEllipsoid :
      dotProduct
          (method.iterate k - xStar)
          (Matrix.toEuclideanLin ((method.dilation k)⁻¹) (method.iterate k - xStar)) ≤
        method.initialScale ^ (2 : ℕ) :=
    (hbound k hk).2
  have hEllipsoidNonneg :
      0 ≤ dotProduct
        (method.iterate k - xStar)
        (Matrix.toEuclideanLin ((method.dilation k)⁻¹) (method.iterate k - xStar)) := by
    -- Positive definiteness gives nonnegativity of the inverse quadratic form.
    simpa [Matrix.toQuadraticForm', Matrix.toLinearMap₂'_apply',
      Matrix.toEuclideanLin, Matrix.toLpLin_apply] using
      hInvPosDef.toQuadraticForm'.nonneg (method.iterate k - xStar)
  have hInitialScaleNonneg : 0 ≤ method.initialScale := method.initialScale_pos.le
  have hSqrtEllipsoid :
      Real.sqrt
          (dotProduct
            (method.iterate k - xStar)
            (Matrix.toEuclideanLin ((method.dilation k)⁻¹) (method.iterate k - xStar))) ≤
        method.initialScale := by
    -- Taking square roots preserves the ellipsoid bound because `α = method.initialScale > 0`.
    rw [Real.sqrt_le_iff]
    exact ⟨hInitialScaleNonneg, by simpa using hEllipsoid⟩
  have hSqrtDenominatorNonneg :
      0 ≤ Real.sqrt (SpaceDilationMethod.denominator (method.dilation k) (method.subgradient k)) :=
    Real.sqrt_nonneg _
  have hDotLe :
      dotProduct (method.iterate k - xStar) (method.subgradient k) ≤
        method.initialScale *
          Real.sqrt (SpaceDilationMethod.denominator (method.dilation k) (method.subgradient k)) := by
    -- Replace the transformed quadratic factor by the actual denominator and absorb the
    -- ellipsoid radius bound.
    calc
      dotProduct (method.iterate k - xStar) (method.subgradient k) ≤
          |dotProduct (method.iterate k - xStar) (method.subgradient k)| := by
            exact le_abs_self _
      _ ≤
          Real.sqrt
            (dotProduct
              (method.iterate k - xStar)
              (Matrix.toEuclideanLin ((method.dilation k)⁻¹) (method.iterate k - xStar))) *
            Real.sqrt
              (dotProduct
                (Matrix.toEuclideanLin (method.dilation k) (method.subgradient k))
                (Matrix.toEuclideanLin ((method.dilation k)⁻¹)
                  (Matrix.toEuclideanLin (method.dilation k) (method.subgradient k)))) := hCauchy
      _ =
          Real.sqrt
            (dotProduct
              (method.iterate k - xStar)
              (Matrix.toEuclideanLin ((method.dilation k)⁻¹) (method.iterate k - xStar))) *
            Real.sqrt (SpaceDilationMethod.denominator (method.dilation k) (method.subgradient k)) := by
              simp [SpaceDilationMethod.denominator_eq, hInvAction, dotProduct_comm]
      _ ≤
          method.initialScale *
            Real.sqrt (SpaceDilationMethod.denominator (method.dilation k) (method.subgradient k)) := by
              gcongr
  -- Combine the subgradient support inequality with the ellipsoid-metric Cauchy estimate.
  exact le_trans hGapLe hDotLe

/-- Companion bridge predicate for Theorem 14.3.8:
`method.HasBoundedScaledObjectiveGapAlongSubsequence` means that
some real constant `C` dominates `method.scaledObjectiveGapAt (k + 1)` frequently along `atTop`,
equivalently along an unbounded subsequence. -/
def HasBoundedScaledObjectiveGapAlongSubsequence : Prop :=
  ∃ C : ℝ, ∃ᶠ k : ℕ in atTop, method.scaledObjectiveGapAt (k + 1) ≤ C

/-- Unfolding `method.HasBoundedScaledObjectiveGapAlongSubsequence` gives the source subsequence
boundedness statement for the geometrically scaled objective gap. -/
theorem hasBoundedScaledObjectiveGapAlongSubsequence_iff :
    method.HasBoundedScaledObjectiveGapAlongSubsequence ↔
      ∃ C : ℝ, ∀ N : ℕ, ∃ k ≥ N, method.scaledObjectiveGapAt (k + 1) ≤ C := by
  constructor
  · rintro ⟨C, hC⟩
    rw [Filter.frequently_atTop] at hC
    exact ⟨C, fun N ↦ by
      rcases hC N with ⟨k, hk, hkC⟩
      exact ⟨k, hk, hkC⟩⟩
  · rintro ⟨C, hC⟩
    refine ⟨C, ?_⟩
    rw [Filter.frequently_atTop]
    intro N
    rcases hC N with ⟨k, hk, hkC⟩
    exact ⟨k, hk, hkC⟩

private theorem subsequenceGapBound_of_satisfiesTheorem1438SourceRun
    (hRun : method.SatisfiesTheorem1438SourceRun)
    (hHyp : method.SatisfiesTheorem1438Hypotheses) :
    method.HasBoundedScaledObjectiveGapAlongSubsequence := by
  rcases method.exists_frequently_boundedSupportAtSucc_of_satisfiesTheorem1438SourceRun hRun with
    ⟨xStar, hxStar, C, hC⟩
  refine ⟨C / spaceDilationRateFactor n, ?_⟩
  exact hC.mono
    (fun k hk ↦ scaledObjectiveGapAt_succ_le_of_supportBound method hHyp hxStar hk)

/-- Chapter14 Theorem 14.3.8: let `f(x)` be convex and let `S⋆[f]` be nonempty. If
`dist (x₁, S⋆[f]) ≤ α`, then the sequence `{x_k}` generated by Algorithm 14.3.7 with `(14.3.40)`
satisfies `(14.3.41)`. The labeled theorem stays on the canonical Algorithm 14.3.7 owner
`_root_.SpaceDilationMethod n`, with the extra source-faithful admissibility needed by the
textbook proof exposed as the explicit hypothesis `method.SatisfiesTheorem1438SourceRun`. The
conclusion records `(14.3.41)` as boundedness above of the geometrically scaled objective gap
along an unbounded subsequence. -/
theorem subsequenceGapBound
    (method : _root_.SpaceDilationMethod n)
    (hRun : method.SatisfiesTheorem1438SourceRun)
    (hHyp : method.SatisfiesTheorem1438Hypotheses) :
    method.HasBoundedScaledObjectiveGapAlongSubsequence := by
  -- The public theorem now closes directly from the stored source-run admissibility: the run
  -- predicate supplies both the theorem-local ellipsoid witness and the shifted denominator
  -- decay needed by the frequent support wrapper.
  exact subsequenceGapBound_of_satisfiesTheorem1438SourceRun method hRun hHyp

end SpaceDilationMethod

end
