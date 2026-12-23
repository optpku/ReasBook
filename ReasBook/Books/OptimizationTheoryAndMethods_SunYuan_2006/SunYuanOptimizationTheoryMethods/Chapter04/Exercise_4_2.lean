/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter04.Theorem_4_3_1
import SunYuanOptimizationTheoryMethods.Chapter04.Theorem_4_3_5
import SunYuanOptimizationTheoryMethods.Chapter04.Theorem_4_1_3

open Filter Topology

-- Chapter 4 already owns the canonical conjugate-gradient iterative-scheme record and the
-- Fletcher-Reeves coefficient used by its update rule. This exercise keeps its explicit objective
-- functions and bridges the quartic run to that owner, while retaining the source exercise's
-- concrete iterate and convergence statements.

section

local notation "Point" => EuclideanSpace ℝ (Fin 2)

/-- The common initial point `x^(0) = (0, 0)ᵀ` for Exercise 4.2. -/
def exercise42InitialPoint : Point := !₂[(0 : ℝ), 0]

/-- The quadratic objective from Exercise 4.2 (1). -/
def exercise42QuadraticObjective (x : Point) : ℝ :=
  x 0 ^ (2 : ℕ) + 2 * x 1 ^ (2 : ℕ) - 2 * x 0 * x 1 + 2 * x 1 + 2

/-- The quartic objective from Exercise 4.2 (2). -/
def exercise42QuarticObjective (x : Point) : ℝ :=
  (x 0 - 1) ^ (4 : ℕ) + (x 0 - x 1) ^ (2 : ℕ)

/-- The first Fletcher-Reeves iterate for `exercise42QuadraticObjective` from `(0, 0)ᵀ`. -/
def exercise42QuadraticFirstIterate : Point := !₂[(0 : ℝ), -((1 / 2 : ℚ) : ℝ)]

/-- The initial gradient of `exercise42QuadraticObjective` at `(0, 0)ᵀ`. -/
def exercise42QuadraticInitialGradient : Point := !₂[(0 : ℝ), 2]

/-- The initial Fletcher-Reeves direction for `exercise42QuadraticObjective` at `(0, 0)ᵀ`. -/
def exercise42QuadraticInitialDirection : Point := !₂[(0 : ℝ), -2]

/-- The first exact line-search step for the quadratic run in Exercise 4.2 (1). -/
def exercise42QuadraticFirstStep : ℝ := ((1 / 4 : ℚ) : ℝ)

/-- The gradient of `exercise42QuadraticObjective` at `exercise42QuadraticFirstIterate`. -/
def exercise42QuadraticSecondGradient : Point := !₂[(1 : ℝ), 0]

/-- The Fletcher-Reeves coefficient used to form the second search direction. -/
def exercise42QuadraticFirstBeta : ℝ := ((1 / 4 : ℚ) : ℝ)

/-- The second Fletcher-Reeves direction for the quadratic run in Exercise 4.2 (1). -/
def exercise42QuadraticSecondDirection : Point := !₂[-(1 : ℝ), -((1 / 2 : ℚ) : ℝ)]

/-- The second exact line-search step for the quadratic run in Exercise 4.2 (1). -/
def exercise42QuadraticSecondStep : ℝ := 1

/-- The global minimizer of `exercise42QuadraticObjective`. -/
def exercise42QuadraticMinimizer : Point := !₂[-(1 : ℝ), -1]

/-- The second iterate of the quadratic Fletcher-Reeves run in Exercise 4.2 (1). -/
def exercise42QuadraticSecondIterate : Point :=
  exercise42QuadraticFirstIterate +
    exercise42QuadraticSecondStep • exercise42QuadraticSecondDirection

/-- The global minimizer of `exercise42QuarticObjective`. -/
def exercise42QuarticMinimizer : Point := !₂[(1 : ℝ), 1]

/-- Helper for Chapter04 Exercise 4.2: the quadratic objective has the explicit affine gradient
`!₂[2 * x 0 - 2 * x 1, 4 * x 1 - 2 * x 0 + 2]`. -/
theorem exercise42QuadraticObjective_hasGradientAt (x : Point) :
    HasGradientAt exercise42QuadraticObjective
      !₂[2 * x 0 - 2 * x 1, 4 * x 1 - 2 * x 0 + 2] x := by
  -- Reuse the chapter's symmetric-quadratic gradient formula with the concrete Hessian data.
  convert
      hasGradientAt_quadraticObjective
        !![(2 : ℝ), -2; -2, 4] !₂[(0 : ℝ), 2] 2
          (by
            unfold Matrix.IsSymm
            ext i j
            fin_cases i <;> fin_cases j <;> norm_num) x using 1
  · funext y
    simp [exercise42QuadraticObjective, quadraticObjective, sub_eq_add_neg, dotProduct]
    ring
  · ext i
    fin_cases i <;>
      simp [Matrix.toEuclideanLin, dotProduct] <;> ring

/-- The quadratic objective has gradient `exercise42QuadraticInitialGradient` at `(0, 0)ᵀ`. -/
theorem exercise42QuadraticInitialGradient_hasGradientAt :
    HasGradientAt exercise42QuadraticObjective
      exercise42QuadraticInitialGradient exercise42InitialPoint := by
  -- Specialize the explicit affine-gradient formula at the prescribed initial point.
  simpa [exercise42QuadraticInitialGradient, exercise42InitialPoint] using
    exercise42QuadraticObjective_hasGradientAt exercise42InitialPoint

/-- The initial Fletcher-Reeves direction for the quadratic run is the negative gradient. -/
theorem exercise42QuadraticInitialDirection_eq :
    exercise42QuadraticInitialDirection = -exercise42QuadraticInitialGradient := by
  -- Evaluate the closed-form vectors coordinatewise.
  ext i
  fin_cases i <;>
    norm_num [exercise42QuadraticInitialDirection, exercise42QuadraticInitialGradient]

/-- The first quadratic Fletcher-Reeves step is an exact line-search minimizer. -/
theorem exercise42QuadraticFirstStep_exactLineSearch :
    IsExactLineSearchStepOnNonnegativeRay
      exercise42QuadraticObjective exercise42InitialPoint
      exercise42QuadraticInitialDirection exercise42QuadraticFirstStep := by
  rw [isExactLineSearchStepOnNonnegativeRay_iff]
  constructor
  · -- The recorded step length lies on the nonnegative ray.
    norm_num [exercise42QuadraticFirstStep]
  · intro α hα
    -- Completing the ray polynomial square identifies `α = 1 / 4` as the minimizer.
    have hsq : 0 ≤ (α - ((1 / 4 : ℚ) : ℝ)) ^ (2 : ℕ) := sq_nonneg _
    simp [LineSearch.profile_apply, exercise42QuadraticObjective, exercise42InitialPoint,
      exercise42QuadraticInitialDirection, exercise42QuadraticFirstStep] at *
    nlinarith

/-- The first quadratic Fletcher-Reeves iterate is obtained from the line-search update. -/
theorem exercise42QuadraticFirstIterate_eq :
    exercise42QuadraticFirstIterate =
      exercise42InitialPoint +
        exercise42QuadraticFirstStep • exercise42QuadraticInitialDirection := by
  -- Evaluate the explicit update formula in both coordinates.
  ext i
  fin_cases i <;>
    norm_num [exercise42QuadraticFirstIterate, exercise42InitialPoint,
      exercise42QuadraticFirstStep, exercise42QuadraticInitialDirection]

/-- The quadratic objective has gradient `exercise42QuadraticSecondGradient`
at `exercise42QuadraticFirstIterate`. -/
theorem exercise42QuadraticSecondGradient_hasGradientAt :
    HasGradientAt exercise42QuadraticObjective
      exercise42QuadraticSecondGradient exercise42QuadraticFirstIterate := by
  -- Specialize the explicit affine-gradient formula at the first accepted iterate.
  convert exercise42QuadraticObjective_hasGradientAt exercise42QuadraticFirstIterate using 1
  ext i
  fin_cases i <;>
    norm_num [exercise42QuadraticSecondGradient, exercise42QuadraticFirstIterate]

/-- The quadratic Fletcher-Reeves coefficient is the canonical Fletcher-Reeves ratio of the
two successive gradients. -/
theorem exercise42QuadraticFirstBeta_eq :
    exercise42QuadraticFirstBeta =
      fletcherReevesCoefficient
        exercise42QuadraticInitialGradient exercise42QuadraticSecondGradient := by
  -- Evaluate the two gradient norms and simplify the Fletcher-Reeves ratio.
  have hPrevDot :
      dotProduct exercise42QuadraticInitialGradient exercise42QuadraticInitialGradient = 4 := by
    norm_num [exercise42QuadraticInitialGradient, dotProduct]
  have hPrev :
      ‖exercise42QuadraticInitialGradient‖ ^ (2 : ℕ) = 4 := by
    calc
      ‖exercise42QuadraticInitialGradient‖ ^ (2 : ℕ) =
          dotProduct exercise42QuadraticInitialGradient exercise42QuadraticInitialGradient := by
            simpa [dotProduct, pow_two] using
              EuclideanSpace.real_norm_sq_eq exercise42QuadraticInitialGradient
      _ = 4 := hPrevDot
  have hNextDot :
      dotProduct exercise42QuadraticSecondGradient exercise42QuadraticSecondGradient = 1 := by
    norm_num [exercise42QuadraticSecondGradient, dotProduct]
  have hNext :
      ‖exercise42QuadraticSecondGradient‖ ^ (2 : ℕ) = 1 := by
    calc
      ‖exercise42QuadraticSecondGradient‖ ^ (2 : ℕ) =
          dotProduct exercise42QuadraticSecondGradient exercise42QuadraticSecondGradient := by
            simpa [dotProduct, pow_two] using
              EuclideanSpace.real_norm_sq_eq exercise42QuadraticSecondGradient
      _ = 1 := hNextDot
  rw [fletcherReevesCoefficient, hPrev, hNext]
  norm_num [exercise42QuadraticFirstBeta]

/-- The second quadratic Fletcher-Reeves direction satisfies the Fletcher-Reeves update rule. -/
theorem exercise42QuadraticSecondDirection_eq :
    exercise42QuadraticSecondDirection =
      -exercise42QuadraticSecondGradient +
        exercise42QuadraticFirstBeta • exercise42QuadraticInitialDirection := by
  -- Evaluate the vector recurrence coordinatewise.
  ext i
  fin_cases i <;>
    norm_num [exercise42QuadraticSecondDirection, exercise42QuadraticSecondGradient,
      exercise42QuadraticFirstBeta, exercise42QuadraticInitialDirection]

/-- The second quadratic Fletcher-Reeves step is an exact line-search minimizer. -/
theorem exercise42QuadraticSecondStep_exactLineSearch :
    IsExactLineSearchStepOnNonnegativeRay
      exercise42QuadraticObjective exercise42QuadraticFirstIterate
      exercise42QuadraticSecondDirection exercise42QuadraticSecondStep := by
  rw [isExactLineSearchStepOnNonnegativeRay_iff]
  constructor
  · -- The recorded second step length is positive.
    norm_num [exercise42QuadraticSecondStep]
  · intro α hα
    -- Completing the second ray polynomial square identifies `α = 1` as the minimizer.
    have hsq : 0 ≤ (α - (1 : ℝ)) ^ (2 : ℕ) := sq_nonneg _
    simp [LineSearch.profile_apply, exercise42QuadraticObjective,
      exercise42QuadraticFirstIterate, exercise42QuadraticSecondDirection,
      exercise42QuadraticSecondStep] at *
    nlinarith

/-- Chapter04 Exercise 4.2 (1): for
`f x = x 0 ^ 2 + 2 * x 1 ^ 2 - 2 * x 0 * x 1 + 2 * x 1 + 2`, the Fletcher-Reeves
conjugate-gradient run from `(0, 0)ᵀ` reaches `!₂[-1, -1]` after the two explicit
exact line-search steps recorded above, and that point is a global minimizer. -/
theorem quadraticFletcherReevesReachesMinimizerFromOrigin :
    exercise42QuadraticSecondIterate = exercise42QuadraticMinimizer ∧
      IsMinOn exercise42QuadraticObjective Set.univ exercise42QuadraticMinimizer := by
  refine ⟨?_, ?_⟩
  · -- Evaluate the closed-form second iterate.
    ext i
    fin_cases i <;>
      norm_num [exercise42QuadraticSecondIterate, exercise42QuadraticFirstIterate,
        exercise42QuadraticSecondStep, exercise42QuadraticSecondDirection,
        exercise42QuadraticMinimizer]
  · rw [isMinOn_univ_iff]
    intro y
    -- Rewrite the objective as a sum of squares centered at the minimizer.
    have hsq1 : 0 ≤ (y 0 - y 1) ^ (2 : ℕ) := sq_nonneg _
    have hsq2 : 0 ≤ (y 1 + 1) ^ (2 : ℕ) := sq_nonneg _
    have hrewrite :
        exercise42QuadraticObjective y =
          (y 0 - y 1) ^ (2 : ℕ) + (y 1 + 1) ^ (2 : ℕ) + 1 := by
      unfold exercise42QuadraticObjective
      ring
    have hminValue :
        exercise42QuadraticObjective exercise42QuadraticMinimizer = 1 := by
      norm_num [exercise42QuadraticObjective, exercise42QuadraticMinimizer]
    rw [hminValue, hrewrite]
    nlinarith

/-- Helper for Chapter04 Exercise 4.2: the `i`-th coordinate projection on `Point` has
gradient `eᵢ`. -/
private theorem exercise42CoordinateProjection_hasGradientAt (i : Fin 2) (x : Point) :
    HasGradientAt (fun y : Point ↦ y i) (EuclideanSpace.single i (1 : ℝ)) x := by
  -- Rewrite the Riesz dual of the basis vector as coordinate evaluation.
  rw [hasGradientAt_iff_hasFDerivAt]
  have hdual :
      InnerProductSpace.toDual ℝ Point (EuclideanSpace.single i (1 : ℝ)) =
        PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) i := by
    ext v
    simp [InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_single_left]
  simpa [hdual] using
    (PiLp.hasFDerivAt_apply (p := 2) (𝕜 := ℝ) (E := fun _ : Fin 2 ↦ ℝ) x i)

/-- Helper for Chapter04 Exercise 4.2: the Riesz dual of `a • eᵢ` is the scaled `i`-th
coordinate projection. -/
private theorem exercise42ToDual_single_eq_smul_proj (i : Fin 2) (a : ℝ) :
    InnerProductSpace.toDual ℝ Point (EuclideanSpace.single i a) =
      a • PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) i := by
  -- Evaluate both continuous linear forms on an arbitrary vector.
  ext v
  simp [InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_single_left]

/-- Helper for Chapter04 Exercise 4.2: the quartic objective has the explicit gradient
`!₂[4 * (x 0 - 1)^3 + 2 * (x 0 - x 1), -2 * (x 0 - x 1)]`. -/
theorem exercise42QuarticObjective_hasGradientAt (x : Point) :
    HasGradientAt exercise42QuarticObjective
      !₂[4 * (x 0 - 1) ^ (3 : ℕ) + 2 * (x 0 - x 1), -2 * (x 0 - x 1)] x := by
  -- Differentiate the two scalar polynomial pieces and then identify the resulting dual map.
  rw [hasGradientAt_iff_hasFDerivAt]
  have hcoord0 := (exercise42CoordinateProjection_hasGradientAt 0 x).hasFDerivAt
  have hcoord1 := (exercise42CoordinateProjection_hasGradientAt 1 x).hasFDerivAt
  have hFirst := hcoord0.sub_const (1 : ℝ)
  have hSecond := hcoord0.sub hcoord1
  let hsum := (hFirst.pow 4).add (hSecond.pow 2)
  refine (hsum.congr_fderiv ?_).congr_of_eventuallyEq ?_
  · -- The raw derivative map is exactly the Riesz dual of the announced gradient vector.
    ext v
    simp [InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_single_left,
      EuclideanSpace.inner_eq_star_dotProduct, dotProduct, sub_eq_add_neg, nsmul_eq_mul]
    ring
  · -- The scalar objective is definitionally the sum of those two polynomial pieces.
    exact Filter.EventuallyEq.of_eq (by
      funext y
      simp [hsum, exercise42QuarticObjective])

/-- Helper for Chapter04 Exercise 4.2: the gradient of `exercise42QuarticObjective` is the
explicit vector field from the source formula. -/
theorem exercise42QuarticObjective_gradient_eq (x : Point) :
    gradient exercise42QuarticObjective x =
      !₂[4 * (x 0 - 1) ^ (3 : ℕ) + 2 * (x 0 - x 1), -2 * (x 0 - x 1)] :=
  (exercise42QuarticObjective_hasGradientAt x).gradient

/-- Internal state used to iterate the quartic Fletcher-Reeves run. -/
private structure QuarticFletcherReevesState where
  x : Point
  d : Point

/-- The initial quartic Fletcher-Reeves state starts at `(0, 0)ᵀ` with direction `!₂[4, 0]`. -/
private def exercise42QuarticInitialState : QuarticFletcherReevesState where
  x := exercise42InitialPoint
  d := !₂[(4 : ℝ), 0]

/-- Helper for Chapter04 Exercise 4.2: if the first search-direction coordinate is nonzero, then
the quartic ray objective eventually dominates its value at the base point. -/
private theorem exercise42QuarticRayTailBoundOfFirstCoordNeZero
    (s : QuarticFletcherReevesState) (hd0 : s.d 0 ≠ 0) :
    ∃ M ≥ 0, ∀ {α : ℝ}, M ≤ α →
      LineSearch.profile exercise42QuarticObjective s.x s.d 0 ≤
        LineSearch.profile exercise42QuarticObjective s.x s.d α := by
  let φ0 := LineSearch.profile exercise42QuarticObjective s.x s.d 0
  let M : ℝ := (|s.x 0 - 1| + (φ0 + 1)) / |s.d 0|
  refine ⟨M, ?_, ?_⟩
  · -- The coercive threshold is nonnegative because both the numerator and denominator are.
    have hφ0_nonneg : 0 ≤ φ0 := by
      dsimp [φ0]
      simp [LineSearch.profile_apply, exercise42QuarticObjective]
      positivity
    have hnum : 0 ≤ |s.x 0 - 1| + (φ0 + 1) := by
      have : 0 ≤ φ0 + 1 := by linarith
      exact add_nonneg (abs_nonneg _) this
    exact div_nonneg hnum (abs_nonneg _)
  · intro α hα
    have hd0abs : 0 < |s.d 0| := abs_pos.mpr hd0
    have hM_nonneg : 0 ≤ M := by
      have hφ0_nonneg : 0 ≤ φ0 := by
        dsimp [φ0]
        simp [LineSearch.profile_apply, exercise42QuarticObjective]
        positivity
      have hnum : 0 ≤ |s.x 0 - 1| + (φ0 + 1) := by
        have : 0 ≤ φ0 + 1 := by linarith
        exact add_nonneg (abs_nonneg _) this
      exact div_nonneg hnum (abs_nonneg _)
    have hα_nonneg : 0 ≤ α := le_trans hM_nonneg hα
    have hφ0_nonneg : 0 ≤ φ0 := by
      dsimp [φ0]
      simp [LineSearch.profile_apply, exercise42QuarticObjective]
      positivity
    -- The choice of `M` forces the affine first coordinate to dominate the base objective.
    have hbound : |s.x 0 - 1| + (φ0 + 1) ≤ α * |s.d 0| := by
      have hmul : M * |s.d 0| ≤ α * |s.d 0| :=
        mul_le_mul_of_nonneg_right hα (abs_nonneg _)
      have hMmul : M * |s.d 0| = |s.x 0 - 1| + (φ0 + 1) := by
        dsimp [M]
        field_simp [hd0abs.ne']
      simpa [hMmul] using hmul
    have hbound' : |1 - s.x 0| + (φ0 + 1) ≤ α * |s.d 0| := by
      simpa [abs_sub_comm, add_assoc, add_left_comm, add_comm] using hbound
    have htriangle : α * |s.d 0| ≤ |s.x 0 - 1 + α * s.d 0| + |1 - s.x 0| := by
      have habs :
          |α * s.d 0| ≤ |s.x 0 - 1 + α * s.d 0| + |1 - s.x 0| := by
        calc
          |α * s.d 0| = |(s.x 0 - 1 + α * s.d 0) - (s.x 0 - 1)| := by ring_nf
          _ ≤ |s.x 0 - 1 + α * s.d 0| + |1 - s.x 0| := by
            simpa [sub_eq_add_neg, abs_sub_comm] using
              norm_add_le (s.x 0 - 1 + α * s.d 0) (-(s.x 0 - 1))
      simpa [abs_mul, abs_of_nonneg hα_nonneg, abs_sub_comm, mul_comm, mul_left_comm, mul_assoc]
        using habs
    have hlarge : φ0 + 1 ≤ |s.x 0 - 1 + α * s.d 0| := by
      nlinarith [hbound', htriangle]
    have hquartic :
        φ0 ≤ (s.x 0 - 1 + α * s.d 0) ^ (4 : ℕ) := by
      have hpowStep :
          (φ0 + 1) ^ (4 : ℕ) ≤ |s.x 0 - 1 + α * s.d 0| ^ (4 : ℕ) :=
        pow_le_pow_left₀ (by linarith) hlarge 4
      have hpowAbs : φ0 ≤ |s.x 0 - 1 + α * s.d 0| ^ (4 : ℕ) := by
        have hone : 1 ≤ φ0 + 1 := by linarith
        have hsq : φ0 + 1 ≤ (φ0 + 1) ^ (2 : ℕ) := by
          nlinarith
        have hsq_ge_one : 1 ≤ (φ0 + 1) ^ (2 : ℕ) := by
          nlinarith
        have hpowSelf : φ0 + 1 ≤ (φ0 + 1) ^ (4 : ℕ) := by
          have hpowSq : (φ0 + 1) ^ (2 : ℕ) ≤ (φ0 + 1) ^ (4 : ℕ) := by
            nlinarith
          exact le_trans hsq hpowSq
        have hstart : φ0 ≤ (φ0 + 1) ^ (4 : ℕ) := by
          linarith
        exact le_trans hstart hpowStep
      have hpowNonneg : 0 ≤ (s.x 0 - 1 + α * s.d 0) ^ (4 : ℕ) := by positivity
      rw [← abs_pow, abs_of_nonneg hpowNonneg] at hpowAbs
      exact hpowAbs
    -- The second summand of the line-search objective is nonnegative, so the quartic core alone
    -- already dominates the base objective beyond `M`.
    calc
      LineSearch.profile exercise42QuarticObjective s.x s.d 0 = φ0 := rfl
      _ ≤ (s.x 0 - 1 + α * s.d 0) ^ (4 : ℕ) := hquartic
      _ ≤ LineSearch.profile exercise42QuarticObjective s.x s.d α := by
        have hsq :
            0 ≤ ((s.x 0 + α * s.d 0) - (s.x 1 + α * s.d 1)) ^ (2 : ℕ) := sq_nonneg _
        simp [LineSearch.profile_apply, exercise42QuarticObjective]
        nlinarith

/-- Helper for Chapter04 Exercise 4.2: if the first search-direction coordinate vanishes but the
second does not, then the quadratic coupling term still makes the ray objective eventually
dominate its base value. -/
private theorem exercise42QuarticRayTailBoundOfFirstCoordZero
    (s : QuarticFletcherReevesState) (hd0 : s.d 0 = 0) (hd1 : s.d 1 ≠ 0) :
    ∃ M ≥ 0, ∀ {α : ℝ}, M ≤ α →
      LineSearch.profile exercise42QuarticObjective s.x s.d 0 ≤
        LineSearch.profile exercise42QuarticObjective s.x s.d α := by
  let M : ℝ := (2 * |s.x 0 - s.x 1|) / |s.d 1|
  refine ⟨M, ?_, ?_⟩
  · -- This threshold is again nonnegative by construction.
    exact div_nonneg (by positivity) (abs_nonneg _)
  · intro α hα
    have hd1abs : 0 < |s.d 1| := abs_pos.mpr hd1
    have hM_nonneg : 0 ≤ M := by
      exact div_nonneg (by positivity) (abs_nonneg _)
    have hα_nonneg : 0 ≤ α := le_trans hM_nonneg hα
    -- The linear tail bound forces the varying squared term to dominate its value at `α = 0`.
    have hbound : 2 * |s.x 0 - s.x 1| ≤ α * |s.d 1| := by
      have hmul : M * |s.d 1| ≤ α * |s.d 1| :=
        mul_le_mul_of_nonneg_right hα (abs_nonneg _)
      have hMmul : M * |s.d 1| = 2 * |s.x 0 - s.x 1| := by
        dsimp [M]
        field_simp [hd1abs.ne']
      simpa [hMmul] using hmul
    have htriangleExact :
        α * |s.d 1| ≤ |s.x 0 - s.x 1| + |α * s.d 1 + (s.x 1 - s.x 0)| := by
      have habs :
          |α * s.d 1| ≤ |s.x 0 - s.x 1| + |α * s.d 1 + (s.x 1 - s.x 0)| := by
        calc
          |α * s.d 1| = |(s.x 0 - s.x 1) - ((s.x 0 - s.x 1) - α * s.d 1)| := by ring_nf
          _ ≤ |s.x 0 - s.x 1| + |α * s.d 1 + (s.x 1 - s.x 0)| := by
            simpa [sub_eq_add_neg, abs_sub_comm, add_assoc, add_left_comm, add_comm] using
              norm_add_le (s.x 0 - s.x 1) (-((s.x 0 - s.x 1) - α * s.d 1))
      simpa [abs_mul, abs_of_nonneg hα_nonneg, abs_sub_comm, sub_eq_add_neg, add_comm, add_left_comm,
        mul_comm, mul_left_comm, mul_assoc] using habs
    have htriangle : α * |s.d 1| ≤ |s.x 0 - s.x 1| + |(s.x 0 - s.x 1) - α * s.d 1| := by
      have habsEq :
          |α * s.d 1 + (s.x 1 - s.x 0)| = |(s.x 0 - s.x 1) - α * s.d 1| := by
        simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using
          (abs_sub_comm (α * s.d 1) (s.x 0 - s.x 1))
      rw [habsEq] at htriangleExact
      exact htriangleExact
    have hlarge : |s.x 0 - s.x 1| ≤ |(s.x 0 - s.x 1) - α * s.d 1| := by
      nlinarith
    have hsquare :
        (s.x 0 - s.x 1) ^ (2 : ℕ) ≤ ((s.x 0 - s.x 1) - α * s.d 1) ^ (2 : ℕ) := by
      have hpow :
          |s.x 0 - s.x 1| ^ (2 : ℕ) ≤ |(s.x 0 - s.x 1) - α * s.d 1| ^ (2 : ℕ) :=
        pow_le_pow_left₀ (abs_nonneg _) hlarge 2
      simpa [abs_pow] using hpow
    -- Under `s.d 0 = 0`, the quartic term is constant and the squared term carries coercivity.
    have hbase :
        LineSearch.profile exercise42QuarticObjective s.x s.d 0 =
          (s.x 0 - 1) ^ (4 : ℕ) + (s.x 0 - s.x 1) ^ (2 : ℕ) := by
      simp [LineSearch.profile_apply, exercise42QuarticObjective]
    have htail :
        LineSearch.profile exercise42QuarticObjective s.x s.d α =
          (s.x 0 - 1) ^ (4 : ℕ) + ((s.x 0 - s.x 1) - α * s.d 1) ^ (2 : ℕ) := by
      simp [LineSearch.profile_apply, exercise42QuarticObjective, hd0]
      ring
    rw [hbase, htail]
    nlinarith [hsquare]

/-- Helper for Chapter04 Exercise 4.2: every nonterminal quartic state admits an exact
line-search minimizer on the nonnegative ray. -/
theorem exercise42QuarticExactLineSearchExists
    (s : QuarticFletcherReevesState)
    (hs : gradient exercise42QuarticObjective s.x ≠ 0) :
    ∃ α : ℝ, IsExactLineSearchStepOnNonnegativeRay exercise42QuarticObjective s.x s.d α := by
  by_cases hsd : s.d = 0
  · -- If the search direction vanishes, the ray objective is constant and `α = 0` is exact.
    let _ := hs
    refine ⟨0, (isExactLineSearchStepOnNonnegativeRay_iff _ _ _ _).2 ?_⟩
    constructor
    · simp
    · intro α hα
      simp [LineSearch.profile_apply, hsd]
  · let φ : ℝ → ℝ := LineSearch.profile exercise42QuarticObjective s.x s.d
    have hExistsOnTail
        (hTail : ∃ M ≥ 0, ∀ {α : ℝ}, M ≤ α → φ 0 ≤ φ α) :
        ∃ α : ℝ, IsExactLineSearchStepOnNonnegativeRay exercise42QuarticObjective s.x s.d α := by
      rcases hTail with ⟨M, hM0, hTail⟩
      have hcont : Continuous φ := by
        -- The ray objective is a polynomial in the scalar parameter.
        change Continuous (fun α : ℝ ↦
          (s.x 0 + α * s.d 0 - 1) ^ (4 : ℕ) +
            ((s.x 0 + α * s.d 0) - (s.x 1 + α * s.d 1)) ^ (2 : ℕ))
        fun_prop
      rcases (isCompact_Icc).exists_isMinOn ⟨0, ⟨le_rfl, hM0⟩⟩ hcont.continuousOn with
        ⟨αStar, hαStar, hminStar⟩
      refine ⟨αStar, (isExactLineSearchStepOnNonnegativeRay_iff _ _ _ _).2 ?_⟩
      refine ⟨hαStar.1, ?_⟩
      intro α hα
      by_cases hαM : α ≤ M
      · exact (isMinOn_iff.mp hminStar) α ⟨hα, hαM⟩
      · -- Outside the compact interval, the chosen tail bound reduces the global comparison to
        -- the base value at `0`.
        have hminZero : φ αStar ≤ φ 0 := (isMinOn_iff.mp hminStar) 0 ⟨le_rfl, hM0⟩
        have htailα : φ 0 ≤ φ α := hTail (le_of_not_ge hαM)
        exact le_trans hminZero htailα
    -- Route correction: split on the first direction coordinate before invoking compactness, so
    -- the coercive branch is reduced to one of the two scalar tail lemmas above.
    by_cases hd0 : s.d 0 = 0
    · have hd1 : s.d 1 ≠ 0 := by
        intro hd1zero
        apply hsd
        ext i
        fin_cases i <;> simp [hd0, hd1zero]
      exact hExistsOnTail <|
        exercise42QuarticRayTailBoundOfFirstCoordZero s hd0 hd1
    · exact hExistsOnTail <|
        exercise42QuarticRayTailBoundOfFirstCoordNeZero s hd0

/-- The canonical exact line-search steplength attached to one quartic Fletcher-Reeves state. -/
private noncomputable def exercise42QuarticStepOfState
    (s : QuarticFletcherReevesState) : ℝ :=
  if hzero : gradient exercise42QuarticObjective s.x = 0 then
    0
  else
    Classical.choose (exercise42QuarticExactLineSearchExists s hzero)

/-- Helper for Chapter04 Exercise 4.2: the branched quartic step selector is exact whenever the
current gradient is nonzero. -/
theorem exercise42QuarticStepOfState_exactLineSearch
    (s : QuarticFletcherReevesState)
    (hs : gradient exercise42QuarticObjective s.x ≠ 0) :
    IsExactLineSearchStepOnNonnegativeRay exercise42QuarticObjective s.x s.d
      (exercise42QuarticStepOfState s) := by
  -- The nonterminal branch simply exposes the chosen exact minimizer.
  simpa [exercise42QuarticStepOfState, hs] using
    Classical.choose_spec (exercise42QuarticExactLineSearchExists s hs)

/-- The successor state obtained by one Fletcher-Reeves step for `exercise42QuarticObjective`. -/
private noncomputable def exercise42QuarticNextState
    (s : QuarticFletcherReevesState) : QuarticFletcherReevesState :=
  let α := exercise42QuarticStepOfState s
  let xNext := s.x + α • s.d
  let g := gradient exercise42QuarticObjective s.x
  let gNext := gradient exercise42QuarticObjective xNext
  let β := fletcherReevesCoefficient g gNext
  { x := xNext
    d := -gNext + β • s.d }

/-- Internal recursive state sequence for the quartic Fletcher-Reeves run. -/
private noncomputable def exercise42QuarticState (k : ℕ) : QuarticFletcherReevesState :=
  (exercise42QuarticNextState^[k]) exercise42QuarticInitialState

/-- Helper for Chapter04 Exercise 4.2: the quartic state recursion unfolds by one application of
`exercise42QuarticNextState`. -/
private theorem exercise42QuarticState_succ (k : ℕ) :
    exercise42QuarticState (k + 1) =
      exercise42QuarticNextState (exercise42QuarticState k) := by
  -- `Function.iterate` records the state update exactly one step at a time.
  simpa [exercise42QuarticState] using
    (Function.iterate_succ_apply' exercise42QuarticNextState k exercise42QuarticInitialState)

/-- The concrete quartic Fletcher-Reeves run from Exercise 4.2 (2), recorded as a value of
the Chapter 4 conjugate-gradient iterative-scheme owner. -/
noncomputable def exercise42QuarticFletcherReevesMethod :
    ConjugateGradientIterativeScheme Point exercise42QuarticObjective where
  x0 := exercise42InitialPoint
  x := fun k ↦ (exercise42QuarticState k).x
  g := fun k ↦
    let s := exercise42QuarticState k
    gradient exercise42QuarticObjective s.x
  d := fun k ↦ (exercise42QuarticState k).d
  α := fun k ↦ exercise42QuarticStepOfState (exercise42QuarticState k)
  β := fun k ↦
    let s := exercise42QuarticState k
    let sNext := exercise42QuarticState (k + 1)
    fletcherReevesCoefficient
      (gradient exercise42QuarticObjective s.x)
      (gradient exercise42QuarticObjective sNext.x)
  x_zero := rfl
  hasGradientAt := by
    -- Reuse the explicit quartic gradient formula at the current recorded state.
    intro k
    simpa [exercise42QuarticObjective_gradient_eq] using
      exercise42QuarticObjective_hasGradientAt (exercise42QuarticState k).x
  direction_zero := by
    -- Evaluate the initial gradient and compare it with the recorded initial direction.
    ext i
    fin_cases i <;>
      norm_num [exercise42QuarticInitialState, exercise42QuarticState,
        exercise42QuarticObjective_gradient_eq, exercise42InitialPoint]
  exactLineSearch := by
    -- The step selector now exposes the chosen exact minimizer directly on nonterminal stages.
    intro k hk
    simpa using
      exercise42QuarticStepOfState_exactLineSearch (exercise42QuarticState k) hk
  iterate_eq := by
    intro k _
    -- Rewrite stage `k + 1` through the one-step state successor and read off its `x` field.
    rw [exercise42QuarticState_succ]
    simp [exercise42QuarticNextState]
  beta_eq := by
    intro k _ _
    rfl
  direction_eq := by
    intro k _ _
    -- Rewrite stage `k + 1` through the one-step state successor and read off its `d` field.
    rw [exercise42QuarticState_succ]
    simp [exercise42QuarticNextState]

/-- Helper for Chapter04 Exercise 4.2: the quartic iterative scheme satisfies the
post-termination stationary continuation required by the Fletcher-Reeves convergence theorem. -/
private theorem exercise42QuarticStationaryContinuation :
    ∀ k : ℕ,
      exercise42QuarticFletcherReevesMethod.g k = 0 →
        exercise42QuarticFletcherReevesMethod.x (k + 1) =
          exercise42QuarticFletcherReevesMethod.x k := by
  intro k hk
  -- Route correction: after termination the branched step selector returns `0`, so the next
  -- iterate is definitionally unchanged.
  have hkState : gradient exercise42QuarticObjective (exercise42QuarticState k).x = 0 := by
    simpa [exercise42QuarticFletcherReevesMethod] using hk
  change (exercise42QuarticState (k + 1)).x = (exercise42QuarticState k).x
  rw [exercise42QuarticState_succ]
  simp [exercise42QuarticNextState, exercise42QuarticStepOfState, hkState]

/-- Helper for Chapter04 Exercise 4.2: the quartic run viewed through the source-facing
`FletcherReevesMethod` owner. -/
private noncomputable def exercise42QuarticFletcherReevesOwner :
    FletcherReevesMethod Point exercise42QuarticObjective where
  toConjugateGradientIterativeScheme := exercise42QuarticFletcherReevesMethod
  stationaryContinuation := by
    intro k hk
    exact exercise42QuarticStationaryContinuation k hk

/-- The quartic Fletcher-Reeves run starts at the prescribed initial point. -/
theorem exercise42QuarticFletcherReevesIterate_zero :
    exercise42QuarticFletcherReevesMethod 0 = exercise42InitialPoint :=
  exercise42QuarticFletcherReevesMethod.x_zero

/-- The initial quartic Fletcher-Reeves gradient is `!₂[-4, 0]`. -/
theorem exercise42QuarticFletcherReevesGradient_zero :
    exercise42QuarticFletcherReevesMethod.g 0 = !₂[-(4 : ℝ), 0] := by
  -- Specialize the explicit quartic gradient formula at the prescribed initial point.
  ext i
  fin_cases i <;>
    norm_num [exercise42QuarticFletcherReevesMethod, exercise42QuarticState,
      exercise42QuarticInitialState, exercise42QuarticObjective_gradient_eq,
      exercise42InitialPoint]

/-- The initial quartic Fletcher-Reeves direction is the negative initial gradient. -/
theorem exercise42QuarticFletcherReevesDirection_zero :
    exercise42QuarticFletcherReevesMethod.d 0 =
      -exercise42QuarticFletcherReevesMethod.g 0 :=
  exercise42QuarticFletcherReevesMethod.direction_zero

/-- The quartic objective has gradient `exercise42QuarticFletcherReevesMethod.g k`
at the `k`-th iterate of the quartic Fletcher-Reeves run. -/
theorem exercise42QuarticFletcherReeves_hasGradientAt (k : ℕ) :
    HasGradientAt exercise42QuarticObjective
      (exercise42QuarticFletcherReevesMethod.g k)
      (exercise42QuarticFletcherReevesMethod.x k) :=
  exercise42QuarticFletcherReevesMethod.hasGradientAt k

/-- The stage-`k` quartic Fletcher-Reeves step is an exact line-search minimizer whenever the
run has not terminated at stage `k`. -/
theorem exercise42QuarticFletcherReevesStep_exactLineSearch (k : ℕ)
    (hk : exercise42QuarticFletcherReevesMethod.g k ≠ 0) :
    IsExactLineSearchStepOnNonnegativeRay exercise42QuarticObjective
      (exercise42QuarticFletcherReevesMethod.x k)
      (exercise42QuarticFletcherReevesMethod.d k)
      (exercise42QuarticFletcherReevesMethod.α k) :=
  exercise42QuarticFletcherReevesMethod.exactLineSearch k hk

/-- The quartic Fletcher-Reeves iterates satisfy the exact line-search update recurrence
whenever the stage-`k` gradient is nonzero. -/
theorem exercise42QuarticFletcherReevesIterate_succ (k : ℕ)
    (hk : exercise42QuarticFletcherReevesMethod.g k ≠ 0) :
    exercise42QuarticFletcherReevesMethod.x (k + 1) =
      exercise42QuarticFletcherReevesMethod.x k +
        exercise42QuarticFletcherReevesMethod.α k •
          exercise42QuarticFletcherReevesMethod.d k :=
  exercise42QuarticFletcherReevesMethod.iterate_eq k hk

/-- The quartic Fletcher-Reeves coefficients are the canonical Fletcher-Reeves ratios of
successive gradients whenever the method continues across both stages. -/
theorem exercise42QuarticFletcherReevesBeta_eq (k : ℕ)
    (hk : exercise42QuarticFletcherReevesMethod.g k ≠ 0)
    (hkNext : exercise42QuarticFletcherReevesMethod.g (k + 1) ≠ 0) :
    exercise42QuarticFletcherReevesMethod.β k =
      fletcherReevesCoefficient
        (exercise42QuarticFletcherReevesMethod.g k)
        (exercise42QuarticFletcherReevesMethod.g (k + 1)) :=
  exercise42QuarticFletcherReevesMethod.beta_eq k hk hkNext

/-- The quartic Fletcher-Reeves directions satisfy the Fletcher-Reeves update recurrence
whenever the method continues across both stages. -/
theorem exercise42QuarticFletcherReevesDirection_succ (k : ℕ)
    (hk : exercise42QuarticFletcherReevesMethod.g k ≠ 0)
    (hkNext : exercise42QuarticFletcherReevesMethod.g (k + 1) ≠ 0) :
    exercise42QuarticFletcherReevesMethod.d (k + 1) =
      -exercise42QuarticFletcherReevesMethod.g (k + 1) +
        exercise42QuarticFletcherReevesMethod.β k •
          exercise42QuarticFletcherReevesMethod.d k :=
  exercise42QuarticFletcherReevesMethod.direction_eq k hk hkNext

/-- Helper for Chapter04 Exercise 4.2: the quartic lower level set through `(0, 0)ᵀ` is
bounded. -/
theorem exercise42QuarticLowerLevelSet_bounded :
    Bornology.IsBounded
      (lowerLevelSetOn Set.univ exercise42QuarticObjective exercise42InitialPoint) := by
  -- Every point in the initial lower level set satisfies a concrete objective-value inequality.
  refine
    (show Bornology.IsBounded (Metric.closedBall (0 : Point) 4) from
      (Metric.isBounded_closedBall : Bornology.IsBounded (Metric.closedBall (0 : Point) 4))).subset
      ?_
  intro x hx
  have hxLe :
      exercise42QuarticObjective x ≤ exercise42QuarticObjective exercise42InitialPoint :=
    ((mem_lowerLevelSetOn Set.univ exercise42QuarticObjective exercise42InitialPoint x).1 hx).2
  have hinit : exercise42QuarticObjective exercise42InitialPoint = 1 := by
    norm_num [exercise42QuarticObjective, exercise42InitialPoint]
  have hobj :
      (x 0 - 1) ^ (4 : ℕ) + (x 0 - x 1) ^ (2 : ℕ) ≤ 1 := by
    rw [hinit] at hxLe
    simpa [exercise42QuarticObjective] using hxLe
  have hquarticLe : (x 0 - 1) ^ (4 : ℕ) ≤ 1 := by
    have hsq_nonneg : 0 ≤ (x 0 - x 1) ^ (2 : ℕ) := sq_nonneg _
    nlinarith
  have hdiffSqLe : (x 0 - x 1) ^ (2 : ℕ) ≤ 1 := by
    have hquartic_nonneg : 0 ≤ (x 0 - 1) ^ (4 : ℕ) := by positivity
    nlinarith
  have hshiftAbs : |x 0 - 1| ≤ 1 := by
    have hshiftSqLe : (x 0 - 1) ^ (2 : ℕ) ≤ 1 := by
      nlinarith [hquarticLe]
    rw [abs_le]
    constructor <;> nlinarith
  have hdiffAbs : |x 0 - x 1| ≤ 1 := by
    rw [abs_le]
    constructor <;> nlinarith
  -- These scalar bounds place the level set inside a single explicit closed ball.
  have hx0_lower : 0 ≤ x 0 := by
    have h := abs_le.mp hshiftAbs
    linarith
  have hx0_upper : x 0 ≤ 2 := by
    have h := abs_le.mp hshiftAbs
    linarith
  have hx0_abs : |x 0| ≤ 2 := by
    rw [abs_le]
    constructor <;> linarith
  have hx1_abs : |x 1| ≤ 3 := by
    have htri' : |x 1| ≤ |x 0| + |x 1 - x 0| := by
      simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using
        norm_add_le (x 0) (-(x 0 - x 1))
    have htri : |x 1| ≤ |x 0| + |x 0 - x 1| := by
      simpa [abs_sub_comm] using htri'
    linarith
  have hnormSq :
      ‖x‖ ^ (2 : ℕ) = x 0 ^ (2 : ℕ) + x 1 ^ (2 : ℕ) := by
    calc
      ‖x‖ ^ (2 : ℕ) = dotProduct x x := by
        simpa [pow_two] using EuclideanSpace.real_norm_sq_eq x
      _ = x 0 ^ (2 : ℕ) + x 1 ^ (2 : ℕ) := by
        simp [dotProduct, pow_two]
  have hnormLe : ‖x‖ ≤ 4 := by
    have hx0_sq : x 0 ^ (2 : ℕ) ≤ 4 := by
      nlinarith [hx0_abs]
    have hx1_sq : x 1 ^ (2 : ℕ) ≤ 9 := by
      nlinarith [hx1_abs]
    have hnormSqLe : ‖x‖ ^ (2 : ℕ) ≤ 16 := by
      rw [hnormSq]
      nlinarith
    nlinarith [hnormSqLe, norm_nonneg x]
  simpa [Metric.mem_closedBall, dist_eq_norm] using hnormLe

/-- Helper for Chapter04 Exercise 4.2: the quartic objective has the unique stationary point
`exercise42QuarticMinimizer`. -/
theorem exercise42QuarticStationaryPoint_iff (x : Point) :
    IsStationaryPoint exercise42QuarticObjective x ↔ x = exercise42QuarticMinimizer := by
  constructor
  · intro hx
    rw [isStationaryPoint_iff, exercise42QuarticObjective_gradient_eq] at hx
    have hcoord1 : -2 * (x 0 - x 1) = 0 := by
      have hcoord1 := congrArg (fun v : Point ↦ v 1) hx.1
      simpa using hcoord1
    have hDiff : x 0 = x 1 := by
      nlinarith [hcoord1]
    have hFirst : x 0 = 1 := by
      have hcoord0 := congrArg (fun v : Point ↦ v 0) hx.1
      have hcoord0' : 4 * (x 0 - 1) ^ (3 : ℕ) = 0 := by
        simpa [hDiff] using hcoord0
      have hCube : (x 0 - 1) ^ (3 : ℕ) = 0 := by
        nlinarith [hcoord0']
      by_contra hFirstNe
      have hShiftNe : x 0 - 1 ≠ 0 := sub_ne_zero.mpr hFirstNe
      exact (pow_ne_zero 3 hShiftNe) hCube
    have hSecond : x 1 = 1 := by
      nlinarith [hDiff, hFirst]
    ext i
    fin_cases i <;> simp [exercise42QuarticMinimizer, hFirst, hSecond]
  · rintro rfl
    rw [isStationaryPoint_iff]
    constructor
    · simpa [exercise42QuarticObjective_gradient_eq, exercise42QuarticMinimizer]
    · exact (exercise42QuarticObjective_hasGradientAt exercise42QuarticMinimizer).differentiableAt

/-- The quartic and the square control the sum of the two Bregman divergences.
This implies an Armijo bound with a uniform parameter at an exact line minimum. -/
private theorem exercise42Quartic_divergence (x y : Point) :
    (1 / 8 : ℝ) * inner ℝ
        (gradient exercise42QuarticObjective x - gradient exercise42QuarticObjective y) (x - y)
      ≤ exercise42QuarticObjective x - exercise42QuarticObjective y -
          inner ℝ (gradient exercise42QuarticObjective y) (x - y) := by
  let a := x 0 - 1
  let b := y 0 - 1
  let c := x 0 - x 1
  let d := y 0 - y 1
  apply sub_nonneg.mp
  convert show 0 ≤
    ((a - b) ^ 2 * ((2 * a + 3 * b) ^ 2 + 11 * b ^ 2)) / 8 +
      3 * (c - d) ^ 2 / 4 by positivity using 1
  simp [a,b,c,d, exercise42QuarticObjective_gradient_eq, exercise42QuarticObjective,
    EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
  ring

private theorem exercise42Quartic_liminf :
    liminf (fun k : ℕ =>
      ‖gradient exercise42QuarticObjective (exercise42QuarticFletcherReevesOwner.x k)‖)
      atTop = 0 := by
  let A := exercise42QuarticFletcherReevesOwner
  let f := exercise42QuarticObjective
  have hC2 : ContDiff ℝ 2 f := by
    unfold f exercise42QuarticObjective
    fun_prop
  refine fletcherReevesConjugateGradient_liminf_gradientNorm_eq_zero f hC2
    A.toConjugateGradientRun
    ⟨A.direction_zero, ?_, A.hasStationaryContinuation⟩
    ⟨1/8, 1/4, by constructor <;> norm_num, A.iterate_eq, by norm_num, ?_⟩
    exercise42QuarticLowerLevelSet_bounded
  · intro k hk hk'
    rw [← A.beta_eq k hk hk']
    exact A.direction_eq k hk hk'
  · intro k hk
    have hd := fletcherReevesDescentDirectionAtStep A hk
    have ha := fletcherReevesStepSize_pos A hk hd
    have horth := fletcherReevesInnerNextGradientDirection_eq_zero A hk hd
    have hinit : HasGradientAt f (A.g k) (A.x k + (0 : ℝ) • A.d k) := by
      simpa using A.hasGradientAt k
    have hzero : deriv (LineSearch.profile f (A.x k) (A.d k)) (A.α k) = 0 :=
      ((A.exactLineSearch k hk).isMinOn.isLocalMin (Ici_mem_nhds ha)).deriv_eq_zero
    refine strongWolfeCondition_iff.mpr ⟨by constructor <;> norm_num, ha, ?_, ?_⟩
    · rw [hinit.deriv_lineSearchObjective_apply]
      change f (A.x k + A.α k • A.d k) ≤
        f (A.x k + (0 : ℝ) • A.d k) + 1 / 8 * A.α k * inner ℝ (A.g k) (A.d k)
      rw [← A.iterate_eq k hk, zero_smul, add_zero]
      have h := exercise42Quartic_divergence (A.x k) (A.x (k+1))
      have hdiff : A.x k - A.x (k+1) = -(A.α k • A.d k) := by
        rw [A.iterate_eq k hk, sub_add_cancel_left]
      rw [A.gradient_eq k, A.gradient_eq (k+1), hdiff, inner_sub_left,
        inner_neg_right, inner_neg_right, real_inner_smul_right, real_inner_smul_right, horth] at h
      unfold f
      linarith
    · rw [hzero, hinit.deriv_lineSearchObjective_apply, abs_zero,
        fletcherReevesInnerGradientDirection_eq_negSq A k hk]
      nlinarith [sq_nonneg ‖A.g k‖]

/-- One vanishing-gradient subsequence determines the limit of all objective values.
The quartic has just one zero, so every cluster point is that zero. -/
theorem exercise42QuarticMapClusterPt_eqMinimizer
    (y : Point)
    (hyLevel :
      y ∈ closure (lowerLevelSetOn Set.univ exercise42QuarticObjective exercise42InitialPoint))
    (hyCluster : MapClusterPt y atTop exercise42QuarticFletcherReevesMethod) :
    y = exercise42QuarticMinimizer := by
  let A := exercise42QuarticFletcherReevesOwner
  let f := exercise42QuarticObjective
  have hC1 : ContDiff ℝ 1 f := by unfold f exercise42QuarticObjective; fun_prop
  have hG : Continuous (gradient f) :=
    continuous_iff_continuousAt.mpr fun _ =>
      fletcherReevesContinuousAt_gradient_of_contDiffAt hC1.contDiffAt
  let K := closure (lowerLevelSetOn Set.univ f A.x0)
  have hc : IsCompact K := exercise42QuarticLowerLevelSet_bounded.isCompact_closure
  have hm : ∀ i : ℕ, A.x i ∈ K :=
    fun i => subset_closure (A.x_mem_lowerLevelSetOn_univ i)
  let g := fun i : ℕ => ‖gradient f (A.x i)‖
  have hu : IsBoundedUnder (· ≤ ·) atTop g := by
    obtain ⟨M,hM⟩ := hc.bddAbove_image hG.norm.continuousOn
    exact ⟨M, eventually_map.mpr <| Eventually.of_forall fun i => hM ⟨A.x i,hm i,rfl⟩⟩
  have hl : IsBoundedUnder (· ≥ ·) atTop g :=
    ⟨0, eventually_map.mpr <| Eventually.of_forall fun _ => norm_nonneg _⟩
  obtain ⟨φ,hgrad,hφ⟩ := exists_seq_tendsto_liminf hu.isCoboundedUnder_ge hl
  have hlim : liminf g atTop = 0 := exercise42Quartic_liminf
  rw [hlim] at hgrad
  obtain ⟨z,_,ψ,hψ,hz⟩ := hc.tendsto_subseq (x := A.x ∘ φ) (fun i => hm _)
  have hstationary : IsStationaryPoint f z := by
    rw [isStationaryPoint_iff]
    refine ⟨norm_eq_zero.mp ?_, hC1.differentiable_one.differentiableAt⟩
    exact tendsto_nhds_unique ((hG.norm.tendsto z).comp hz)
      (hgrad.comp hψ.tendsto_atTop)
  have hzmin := (exercise42QuarticStationaryPoint_iff z).mp hstationary
  obtain ⟨l, ht⟩ := fletcherReevesObjective_tendsto A
    exercise42QuarticLowerLevelSet_bounded (fun _ _ => hC1.contDiffAt)
  have hzval : f z = l :=
    tendsto_nhds_unique ((hC1.continuous.tendsto z).comp hz)
      ((ht.comp hφ).comp hψ.tendsto_atTop)
  obtain ⟨κ,hκ,hky⟩ := hyCluster.tendsto_subseq
  have hyval : f y = l :=
    tendsto_nhds_unique ((hC1.continuous.tendsto y).comp hky) (ht.comp hκ.tendsto_atTop)
  rw [← hzval, hzmin] at hyval
  norm_num [f,exercise42QuarticObjective,exercise42QuarticMinimizer] at hyval
  have hx : (y 0 - 1) ^ 4 = 0 := by nlinarith [sq_nonneg ((y 0 - 1)^2)]
  have hy : (y 0 - y 1) ^ 2 = 0 := by linarith
  have hx' := sub_eq_zero.mp (eq_zero_of_pow_eq_zero hx)
  have hy' := sub_eq_zero.mp (eq_zero_of_pow_eq_zero hy)
  ext i
  fin_cases i <;> simp [exercise42QuarticMinimizer, ← hy', hx']

/-- Chapter04 Exercise 4.2 (2): for
`f x = (x 0 - 1) ^ 4 + (x 0 - x 1) ^ 2`, the concrete Fletcher-Reeves run from
`(0, 0)ᵀ` recorded by `exercise42QuarticFletcherReevesMethod`
converges to `!₂[1, 1]`, and that point is a global minimizer. -/
theorem quarticFletcherReevesConvergesFromOrigin :
    Tendsto exercise42QuarticFletcherReevesMethod atTop (𝓝 exercise42QuarticMinimizer) ∧
      IsMinOn exercise42QuarticObjective Set.univ exercise42QuarticMinimizer := by
  refine ⟨?_, ?_⟩
  · -- TODO: use `exercise42QuarticFletcherReevesOwner`, the bounded lower level set, and the
    -- unique stationary-cluster characterization to upgrade subsequential stationarity to full
    -- convergence through `IsCompact.tendsto_nhds_of_unique_mapClusterPt`.
    let LevelSet :=
      closure (lowerLevelSetOn Set.univ exercise42QuarticObjective exercise42InitialPoint)
    have hCompact : IsCompact LevelSet :=
      exercise42QuarticLowerLevelSet_bounded.isCompact_closure
    have hMem : ∀ᶠ k in atTop, exercise42QuarticFletcherReevesMethod k ∈ LevelSet := by
      exact Filter.Eventually.of_forall fun k ↦
        subset_closure (exercise42QuarticFletcherReevesOwner.x_mem_lowerLevelSetOn_univ k)
    -- The compact closure has a unique cluster point, namely the unique stationary point.
    refine hCompact.tendsto_nhds_of_unique_mapClusterPt hMem ?_
    intro y hyLevel hyCluster
    exact exercise42QuarticMapClusterPt_eqMinimizer y hyLevel hyCluster
  · rw [isMinOn_univ_iff]
    intro y
    -- The quartic objective is a sum of nonnegative terms vanishing at `(1, 1)`.
    have hpow : 0 ≤ (y 0 - 1) ^ (4 : ℕ) := by positivity
    have hsq : 0 ≤ (y 0 - y 1) ^ (2 : ℕ) := sq_nonneg _
    have hminValue :
        exercise42QuarticObjective exercise42QuarticMinimizer = 0 := by
      norm_num [exercise42QuarticObjective, exercise42QuarticMinimizer]
    rw [hminValue, exercise42QuarticObjective]
    nlinarith

end
