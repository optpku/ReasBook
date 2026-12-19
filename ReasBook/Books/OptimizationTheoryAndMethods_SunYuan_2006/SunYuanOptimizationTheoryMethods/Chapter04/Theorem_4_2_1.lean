/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import ReasLib.LinearAlgebra.Krylov.Recurrence
import SunYuanOptimizationTheoryMethods.Chapter01.Definition_1_2_3
import SunYuanOptimizationTheoryMethods.Chapter04.Algorithm_4_2_extra_1
import SunYuanOptimizationTheoryMethods.Chapter04.Theorem_4_1_3
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Matrix.PosDef

open Matrix

noncomputable section

-- Domain sampling for this item:
-- * primary domain: conjugate-gradient recurrences for positive-definite quadratic objectives on
--   `ℝ^n`;
-- * inspected owner declarations in the chapter/project domain:
--   `ConjugateGradientRun`,
--   `ConjugateGradientIterativeScheme`,
--   `quadraticObjective`,
--   `posDefEigenvalues`;
-- * source/core/bridge triage:
--   `ConjugateGradientIterativeScheme` is the core/canonical owner for the common run data and
--   Fletcher-Reeves recurrence,
--   `quadraticObjective` is the canonical quadratic objective owner already used earlier in the
--   chapter,
--   and `LinearConjugateGradientMethod` is a source-facing quadratic specialization that adds
--   only the linear-system residual identification and the stronger whole-line exact line search;
-- * primitive data vs derived API:
--   the iterate, gradient, direction, step-size, and Fletcher-Reeves coefficient sequences are
--   primitive in `ConjugateGradientIterativeScheme`,
--   while the affine residual formula, whole-line exact line search, quadratic step-size and
--   coefficient formulas, and post-termination continuation are the derived/source-specific layer
--   recorded here.

section

variable {n : ℕ}

local notation "Point" => ConjugateGradientPoint n

/-- A linear conjugate-gradient method for the linear system
`Matrix.toEuclideanLin G x + b = 0` is the quadratic specialization of the chapter's
conjugate-gradient run data. The source-facing structure records the iterate, residual,
direction, step-size, and Fletcher-Reeves coefficient sequences together with the quadratic
residual identity `g_k = G x_k + b`, whole-line exact line search, the textbook quotient
formulas, and the post-termination stationary continuation. -/
structure LinearConjugateGradientMethod
    (G : Matrix (Fin n) (Fin n) ℝ) (b : Point) where
  x0 : Point
  x : ℕ → Point
  g : ℕ → Point
  d : ℕ → Point
  α : ℕ → ℝ
  β : ℕ → ℝ
  x_zero : x 0 = x0
  hasGradientAt : ∀ k : ℕ, HasGradientAt (quadraticObjective G b 0) (g k) (x k)
  direction_zero : d 0 = -g 0
  iterate_eq :
    ∀ k : ℕ, g k ≠ 0 →
      x (k + 1) = x k + α k • d k
  gradient_eq_residual :
    ∀ k : ℕ, g k = Matrix.toEuclideanLin G (x k) + b
  exactLineSearchOnLine :
    ∀ k : ℕ, g k ≠ 0 →
      IsMinOn (LineSearch.profile (quadraticObjective G b 0) (x k) (d k)) Set.univ (α k)
  direction_ne_zero :
    ∀ k : ℕ, g k ≠ 0 → d k ≠ 0
  stepSize_denom_ne_zero :
    ∀ k : ℕ, g k ≠ 0 →
      dotProduct (d k) (Matrix.toEuclideanLin G (d k)) ≠ 0
  stepSize_eq :
    ∀ k : ℕ, g k ≠ 0 →
      α k =
        dotProduct (g k) (g k) /
          dotProduct (d k) (Matrix.toEuclideanLin G (d k))
  beta_denom_ne_zero :
    ∀ k : ℕ, g k ≠ 0 →
      dotProduct (g k) (g k) ≠ 0
  beta_eq_dotProduct :
    ∀ k : ℕ, g k ≠ 0 →
      β k =
        dotProduct (g (k + 1)) (g (k + 1)) /
          dotProduct (g k) (g k)
  direction_eq_nonterminal :
    ∀ k : ℕ, g k ≠ 0 →
      d (k + 1) = -g (k + 1) + β k • d k
  stationaryContinuation :
    ∀ k : ℕ, g k = 0 → x (k + 1) = x k
  direction_eq_zero_of_terminated :
    ∀ k : ℕ, g k = 0 → d k = 0

/-- The number of distinct real eigenvalues of a positive-definite real matrix `G`. -/
def posDefDistinctEigenvalueCount {G : Matrix (Fin n) (Fin n) ℝ} (hG : G.PosDef) : ℕ :=
  Nat.card { μ : ℝ // μ ∈ Set.range (posDefEigenvalues G hG) }

/-- `A.IsFirstTerminatingIndex k` means that `k` is the first stage at which the recorded
gradient/residual vanishes. -/
def LinearConjugateGradientMethod.IsFirstTerminatingIndex
    {G : Matrix (Fin n) (Fin n) ℝ} {b : Point}
    (A : LinearConjugateGradientMethod G b) (k : ℕ) : Prop :=
  A.g k = 0 ∧ ∀ t : ℕ, t < k → A.g t ≠ 0

/-- `A.IsFirstTerminatingIndex k` unfolds to termination at `k` together with nontermination at
every earlier stage. -/
theorem LinearConjugateGradientMethod.isFirstTerminatingIndex_iff
    {G : Matrix (Fin n) (Fin n) ℝ} {b : Point}
    (A : LinearConjugateGradientMethod G b) (k : ℕ) :
    A.IsFirstTerminatingIndex k ↔
      A.g k = 0 ∧ ∀ t : ℕ, t < k → A.g t ≠ 0 :=
  Iff.rfl

/-- At stage `0`, the recorded gradient is the residual `G x₀ + b`. -/
theorem LinearConjugateGradientMethod.gradient_zero_eq
    {G : Matrix (Fin n) (Fin n) ℝ} {b : Point}
    (A : LinearConjugateGradientMethod G b) :
    A.g 0 = Matrix.toEuclideanLin G A.x0 + b := by
  simpa [A.x_zero] using A.gradient_eq_residual 0

/-- The recorded gradient/residual satisfies the affine quadratic update formula. -/
theorem LinearConjugateGradientMethod.residual_eq
    {b : Point} (A : LinearConjugateGradientMethod G b) {k : ℕ} (hk : A.g k ≠ 0) :
    A.g (k + 1) = A.g k + A.α k • Matrix.toEuclideanLin G (A.d k) := by
  -- Rewrite the recorded gradients at stages `k` and `k + 1` as affine residuals.
  have hgk : A.g k = Matrix.toEuclideanLin G (A.x k) + b :=
    A.gradient_eq_residual k
  have hgk1 : A.g (k + 1) = Matrix.toEuclideanLin G (A.x (k + 1)) + b :=
    A.gradient_eq_residual (k + 1)
  have hUpdate :
      Matrix.toEuclideanLin G (A.x (k + 1)) + b =
        Matrix.toEuclideanLin G (A.x k + A.α k • A.d k) + b := by
    -- Transport the iterate update through the affine residual expression.
    exact congrArg (fun x : Point ↦ Matrix.toEuclideanLin G x + b) (A.iterate_eq k hk)
  -- Substitute the iterate update and use linearity of `Matrix.toEuclideanLin`.
  calc
    A.g (k + 1) = Matrix.toEuclideanLin G (A.x (k + 1)) + b := hgk1
    _ = Matrix.toEuclideanLin G (A.x k + A.α k • A.d k) + b := hUpdate
    _ = Matrix.toEuclideanLin G (A.x k) + A.α k • Matrix.toEuclideanLin G (A.d k) + b := by
      simp
    _ = A.g k + A.α k • Matrix.toEuclideanLin G (A.d k) := by
      rw [hgk]
      abel

/-- Once a linear conjugate-gradient residual vanishes at stage `k`, it vanishes at every later
stage. -/
theorem LinearConjugateGradientMethod.terminatedAt_mono
    {b : Point} (A : LinearConjugateGradientMethod G b) {k t : ℕ}
    (hk : A.g k = 0) (hkt : k ≤ t) :
    A.g t = 0 := by
  induction hkt with
  | refl =>
      exact hk
  | @step t hkt ih =>
      have hGrad_t : HasGradientAt (quadraticObjective G b 0) 0 (A.x t) := by
        simpa [ih] using A.hasGradientAt t
      have hxt1 : A.x (t + 1) = A.x t :=
        A.stationaryContinuation t ih
      have hGrad_t1 : HasGradientAt (quadraticObjective G b 0) (A.g (t + 1)) (A.x t) := by
        simpa [hxt1] using A.hasGradientAt (t + 1)
      exact hGrad_t1.unique hGrad_t

/-- After termination, the recorded gradient/residual stays equal to `0` at every later stage. -/
theorem LinearConjugateGradientMethod.g_eq_zero_of_terminatedAt
    {b : Point} (A : LinearConjugateGradientMethod G b) {k t : ℕ}
    (hk : A.g k = 0) (hkt : k ≤ t) :
    A.g t = 0 := by
  exact A.terminatedAt_mono hk hkt

/-- After termination, all later search directions are the zero vector. -/
theorem LinearConjugateGradientMethod.d_eq_zero_of_terminatedAt
    {b : Point} (A : LinearConjugateGradientMethod G b) {k t : ℕ}
    (hk : A.g k = 0) (hkt : k ≤ t) :
    A.d t = 0 :=
  A.direction_eq_zero_of_terminated t <| A.g_eq_zero_of_terminatedAt hk hkt

/-- After termination, the iterate sequence stays constant. -/
theorem LinearConjugateGradientMethod.x_eq_of_terminatedAt
    {b : Point} (A : LinearConjugateGradientMethod G b) {k t : ℕ}
    (hk : A.g k = 0) (hkt : k ≤ t) :
    A.x t = A.x k := by
  induction hkt with
  | refl =>
      rfl
  | @step t hkt ih =>
      have hgt : A.g t = 0 :=
        A.g_eq_zero_of_terminatedAt hk hkt
      calc
        A.x (t + 1) = A.x t := A.stationaryContinuation t hgt
        _ = A.x k := ih

/-- The span of the first `i + 1` residuals/gradients in a linear conjugate-gradient run. -/
def LinearConjugateGradientMethod.residualSubspace
    {G : Matrix (Fin n) (Fin n) ℝ} {b : Point}
    (A : LinearConjugateGradientMethod G b) (i : ℕ) :
    Submodule ℝ Point :=
  Submodule.span ℝ (Set.range (fun j : Fin (i + 1) ↦ A.g j))

/-- The span of the first `i + 1` search directions in a linear conjugate-gradient run. -/
def LinearConjugateGradientMethod.directionSubspace
    {G : Matrix (Fin n) (Fin n) ℝ} {b : Point}
    (A : LinearConjugateGradientMethod G b) (i : ℕ) :
    Submodule ℝ Point :=
  Submodule.span ℝ (Set.range (fun j : Fin (i + 1) ↦ A.d j))

/-- Helper for Chapter04 Theorem 4.2.1: exact line search on the full affine line makes the next
residual orthogonal to the current search direction. -/
theorem LinearConjugateGradientMethod.residual_orthogonal_current_direction
    {b : Point} (A : LinearConjugateGradientMethod G b) {k : ℕ} (hk : A.g k ≠ 0) :
    dotProduct (A.g (k + 1)) (A.d k) = 0 := by
  have hMin := A.exactLineSearchOnLine k hk
  have hUpdate := A.iterate_eq k hk
  have hLocalMin :
      IsLocalMin
        (LineSearch.profile (quadraticObjective G b 0) (A.x k) (A.d k))
        (A.α k) := by
    -- A minimum on `Set.univ` is a local minimum at the accepted step.
    exact hMin.isLocalMin <| by simp
  have hDerivZero :
      deriv (LineSearch.profile (quadraticObjective G b 0) (A.x k) (A.d k))
        (A.α k) = 0 :=
    hLocalMin.deriv_eq_zero
  have hGrad :
      HasGradientAt (quadraticObjective G b 0) (A.g (k + 1))
        (A.x k + A.α k • A.d k) := by
    -- Rewrite the recorded next gradient onto the accepted line-search point.
    simpa [hUpdate] using A.hasGradientAt (k + 1)
  have hDeriv :
      deriv (LineSearch.profile (quadraticObjective G b 0) (A.x k) (A.d k))
        (A.α k) = dotProduct (A.g (k + 1)) (A.d k) := by
    -- Differentiate the line-search profile by the gradient-direction pairing formula.
    simpa [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] using
      hGrad.deriv_lineSearchObjective_apply
  rw [hDeriv] at hDerivZero
  exact hDerivZero

/-- A nonterminal linear conjugate-gradient step carries exact line search on the whole line, a
nonzero search direction, well-defined quadratic quotients, and the textbook updates for the next
iterate, gradient/residual, and direction. -/
theorem LinearConjugateGradientMethod.nonterminalStep
    (A : LinearConjugateGradientMethod G b) {k : ℕ} (hk : A.g k ≠ 0) :
    IsMinOn (LineSearch.profile (quadraticObjective G b 0) (A.x k) (A.d k))
      Set.univ (A.α k) ∧
      A.d k ≠ 0 ∧
      dotProduct (A.d k) (Matrix.toEuclideanLin G (A.d k)) ≠ 0 ∧
      A.α k =
        dotProduct (A.g k) (A.g k) /
          dotProduct (A.d k) (Matrix.toEuclideanLin G (A.d k)) ∧
      A.x (k + 1) = A.x k + A.α k • A.d k ∧
      A.g (k + 1) = A.g k + A.α k • Matrix.toEuclideanLin G (A.d k) ∧
      dotProduct (A.g k) (A.g k) ≠ 0 ∧
      A.β k =
        dotProduct (A.g (k + 1)) (A.g (k + 1)) /
          dotProduct (A.g k) (A.g k) ∧
      A.d (k + 1) = -A.g (k + 1) + A.β k • A.d k := by
  refine ⟨A.exactLineSearchOnLine k hk, A.direction_ne_zero k hk, A.stepSize_denom_ne_zero k hk,
    A.stepSize_eq k hk, A.iterate_eq k hk, A.residual_eq hk, A.beta_denom_ne_zero k hk,
    A.beta_eq_dotProduct k hk, A.direction_eq_nonterminal k hk⟩

/-- The `i`-th Krylov subspace generated by `g₀, G g₀, ..., G^i g₀`. -/
def conjugateGradientKrylovSubspace
    (G : Matrix (Fin n) (Fin n) ℝ) (g0 : Point) (i : ℕ) : Submodule ℝ Point :=
  Submodule.span ℝ (Set.range (fun j : Fin (i + 1) ↦ Matrix.toEuclideanLin (G ^ (j : ℕ)) g0))

/-- A positive-definite `n × n` real matrix has at most `n` distinct eigenvalues. -/
theorem posDefDistinctEigenvalueCount_le
    {G : Matrix (Fin n) (Fin n) ℝ} (hG : G.PosDef) :
    posDefDistinctEigenvalueCount hG ≤ n := by
  -- The distinct eigenvalues are hit by the eigenvalue map from `Fin n`.
  let eigenvalueInRange : Fin n → { μ : ℝ // μ ∈ Set.range (posDefEigenvalues G hG) } :=
    fun i ↦ ⟨posDefEigenvalues G hG i, ⟨i, rfl⟩⟩
  have hsurj : Function.Surjective eigenvalueInRange := by
    intro μ
    rcases μ.2 with ⟨i, hi⟩
    refine ⟨i, Subtype.ext ?_⟩
    simpa [eigenvalueInRange] using hi
  simpa [posDefDistinctEigenvalueCount, eigenvalueInRange] using
    (Nat.card_le_card_of_surjective eigenvalueInRange hsurj)

/-- Helper for Chapter04 Theorem 4.2.1: positive definiteness makes `uᵀ G v` symmetric. -/
private theorem dotProduct_mulVec_comm_of_posDef
    {G : Matrix (Fin n) (Fin n) ℝ} (hG : G.PosDef) (u v : Point) :
    dotProduct u (G.mulVec v) = dotProduct v (G.mulVec u) := by
  have hsymm : G.IsSymm := posDef_isSymm hG
  simpa [hsymm.eq] using Matrix.dotProduct_transpose_mulVec G u v

/-- Helper for Chapter04 Theorem 4.2.1: the exact-line-search linear conjugate-gradient
recurrence propagates the full prefix package of residual-direction orthogonality, residual
orthogonality, the current `d_iᵀ g_i` identity, the constant pairing with earlier residuals, and
`G`-conjugacy. -/
private theorem prefixOrthogonalityInvariant
    (G : Matrix (Fin n) (Fin n) ℝ) (hG : G.PosDef) (b : Point)
    (A : LinearConjugateGradientMethod G b) :
    ∀ i : ℕ,
      (∀ j : ℕ, j < i → dotProduct (A.g i) (A.d j) = 0) ∧
      (∀ j : ℕ, j < i → dotProduct (A.g i) (A.g j) = 0) ∧
      dotProduct (A.d i) (A.g i) = -dotProduct (A.g i) (A.g i) ∧
      (∀ j : ℕ, j < i →
        dotProduct (A.d i) (A.g j) = -dotProduct (A.g i) (A.g i)) ∧
      (∀ j : ℕ, j < i → dotProduct (A.d i) (Matrix.toEuclideanLin G (A.d j)) = 0) := by
  intro i
  induction i with
  | zero =>
      -- At the initial stage the steepest-descent initialization gives the whole package.
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · intro j hj
        exact (Nat.not_lt_zero _ hj).elim
      · intro j hj
        exact (Nat.not_lt_zero _ hj).elim
      · rw [A.direction_zero]
        simp
      · intro j hj
        exact (Nat.not_lt_zero _ hj).elim
      · intro j hj
        exact (Nat.not_lt_zero _ hj).elim
  | succ i ih =>
      by_cases hgi : A.g i = 0
      · -- Route correction: once the run has terminated, every later residual and direction is
        -- zero, so the whole invariant package collapses immediately.
        have hgNext : A.g (i + 1) = 0 :=
          A.g_eq_zero_of_terminatedAt hgi (Nat.le_succ i)
        have hdNext : A.d (i + 1) = 0 :=
          A.direction_eq_zero_of_terminated (i + 1) hgNext
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · intro j hj
          simp [hgNext]
        · intro j hj
          simp [hgNext]
        · simp [hgNext, hdNext]
        · intro j hj
          simp [hgNext, hdNext]
        · intro j hj
          simp [hdNext]
      · rcases ih with ⟨ihGradDir, ihGradGrad, ihDirGrad, ihDirPrevGrad, ihConj⟩
        rcases A.nonterminalStep hgi with
          ⟨_, _, _, _, _, hResidual, hgg_ne, hBeta, hDir⟩
        have hdirGrad :
            dotProduct (A.d (i + 1)) (A.g (i + 1)) =
              -dotProduct (A.g (i + 1)) (A.g (i + 1)) := by
          have hOrth : dotProduct (A.g (i + 1)) (A.d i) = 0 :=
            A.residual_orthogonal_current_direction hgi
          -- Expand the Fletcher-Reeves update and kill the carry term by exact line search.
          calc
            dotProduct (A.d (i + 1)) (A.g (i + 1)) =
                dotProduct (-A.g (i + 1) + A.β i • A.d i) (A.g (i + 1)) := by
                  rw [hDir]
            _ = -dotProduct (A.g (i + 1)) (A.g (i + 1)) +
                  A.β i * dotProduct (A.d i) (A.g (i + 1)) := by
                  simp [add_dotProduct, smul_dotProduct]
            _ = -dotProduct (A.g (i + 1)) (A.g (i + 1)) := by
                  rw [dotProduct_comm (A.d i) (A.g (i + 1)), hOrth]
                  ring
        have hgradDir :
            ∀ j : ℕ, j < i + 1 → dotProduct (A.g (i + 1)) (A.d j) = 0 := by
          intro j hj
          rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj) with rfl | hj_lt
          · exact A.residual_orthogonal_current_direction hgi
          · -- The residual update preserves orthogonality to earlier directions by conjugacy.
            calc
              dotProduct (A.g (i + 1)) (A.d j) =
                  dotProduct (A.g i + A.α i • Matrix.toEuclideanLin G (A.d i)) (A.d j) := by
                    rw [hResidual]
              _ = dotProduct (A.g i) (A.d j) +
                    A.α i * dotProduct (A.d j) (Matrix.toEuclideanLin G (A.d i)) := by
                    simp [dotProduct_add, dotProduct_smul, dotProduct_comm]
              _ = dotProduct (A.g i) (A.d j) +
                    A.α i * dotProduct (A.d i) (Matrix.toEuclideanLin G (A.d j)) := by
                    have hcomm :
                        dotProduct (A.d j) (Matrix.toEuclideanLin G (A.d i)) =
                          dotProduct (A.d i) (Matrix.toEuclideanLin G (A.d j)) := by
                      simpa [Matrix.toEuclideanLin, Matrix.toLpLin_apply] using
                        dotProduct_mulVec_comm_of_posDef hG (A.d j) (A.d i)
                    rw [hcomm]
              _ = 0 := by
                    rw [ihGradDir j hj_lt, ihConj j hj_lt]
                    ring
        have hgradGrad :
            ∀ j : ℕ, j < i + 1 → dotProduct (A.g (i + 1)) (A.g j) = 0 := by
          intro j hj
          rcases Nat.eq_zero_or_pos j with rfl | hj_pos
          · -- The initial direction is `-g₀`, so residual-direction orthogonality yields `g ⟂ g₀`.
            simpa [A.direction_zero, dotProduct_comm] using hgradDir 0 (Nat.zero_lt_succ i)
          · have hdir_j :
              A.d j = -A.g j + A.β (j - 1) • A.d (j - 1) := by
              have hj_prev_nonzero : A.g (j - 1) ≠ 0 := by
                intro hgj
                exact hgi <|
                  A.g_eq_zero_of_terminatedAt hgj
                    (Nat.le_trans (Nat.sub_le _ _) (Nat.le_of_lt_succ hj))
              simpa [Nat.sub_add_cancel hj_pos] using
                (A.direction_eq_nonterminal (j - 1) hj_prev_nonzero)
            have hprevDir :
                dotProduct (A.g (i + 1)) (A.d (j - 1)) = 0 :=
              hgradDir (j - 1) (lt_of_le_of_lt (Nat.sub_le _ _) hj)
            have hcalc :
                -dotProduct (A.g (i + 1)) (A.g j) +
                    A.β (j - 1) * dotProduct (A.g (i + 1)) (A.d (j - 1)) = 0 := by
              simpa [hdir_j, dotProduct_add, dotProduct_smul] using hgradDir j hj
            have hcalc' : -dotProduct (A.g (i + 1)) (A.g j) = 0 := by
              simpa [hprevDir] using hcalc
            linarith
        have hBetaMul :
            A.β i * (-dotProduct (A.g i) (A.g i)) =
              -dotProduct (A.g (i + 1)) (A.g (i + 1)) := by
          calc
            A.β i * (-dotProduct (A.g i) (A.g i)) =
                (dotProduct (A.g (i + 1)) (A.g (i + 1)) /
                    dotProduct (A.g i) (A.g i)) *
                  (-dotProduct (A.g i) (A.g i)) := by
                    rw [hBeta]
            _ = -dotProduct (A.g (i + 1)) (A.g (i + 1)) := by
                  field_simp [hgg_ne]
        have hdirPairPrev :
            ∀ j : ℕ, j < i + 1 →
              dotProduct (A.d (i + 1)) (A.g j) =
                -dotProduct (A.g (i + 1)) (A.g (i + 1)) := by
          intro j hj
          have hj_le : j ≤ i := Nat.le_of_lt_succ hj
          have hPrevPair :
              dotProduct (A.d i) (A.g j) =
                dotProduct (A.d i) (A.g i) := by
            rcases Nat.eq_or_lt_of_le hj_le with rfl | hj_lt
            · rfl
            · rw [ihDirPrevGrad j hj_lt, ihDirGrad]
          calc
            dotProduct (A.d (i + 1)) (A.g j) =
                dotProduct (-A.g (i + 1) + A.β i • A.d i) (A.g j) := by
                  rw [hDir]
            _ = -dotProduct (A.g (i + 1)) (A.g j) +
                  A.β i * dotProduct (A.d i) (A.g j) := by
                  simp [add_dotProduct, smul_dotProduct]
            _ = A.β i * dotProduct (A.d i) (A.g i) := by
                  rw [hgradGrad j hj, hPrevPair]
                  ring
            _ = A.β i * (-dotProduct (A.g i) (A.g i)) := by
                  rw [ihDirGrad]
            _ = -dotProduct (A.g (i + 1)) (A.g (i + 1)) := hBetaMul
        have hconj :
            ∀ j : ℕ, j < i + 1 →
              dotProduct (A.d (i + 1)) (Matrix.toEuclideanLin G (A.d j)) = 0 := by
          intro j hj
          have hj_nonzero : A.g j ≠ 0 := by
            intro hgj
            exact hgi <|
              A.g_eq_zero_of_terminatedAt hgj (Nat.le_of_lt_succ hj)
          rcases A.nonterminalStep hj_nonzero with
            ⟨_, _, hdenom_j, hAlpha_j, _, hResidual_j, _, _, _⟩
          have hAlpha_ne : A.α j ≠ 0 := by
            rw [hAlpha_j]
            exact div_ne_zero (A.beta_denom_ne_zero j hj_nonzero) hdenom_j
          have hstepPair :
              dotProduct (A.d (i + 1)) (A.g (j + 1)) =
                dotProduct (A.d (i + 1)) (A.g j) := by
            rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj) with hEq | hj_lt_i
            · rw [hEq, hdirGrad]
              simpa [hEq] using (hdirPairPrev j hj).symm
            · rw [hdirPairPrev (j + 1) (Nat.succ_lt_succ hj_lt_i), hdirPairPrev j hj]
          have hrewrite :
              dotProduct (A.d (i + 1)) (A.g (j + 1)) =
                dotProduct (A.d (i + 1)) (A.g j) +
                  A.α j *
                    dotProduct (A.d (i + 1)) (Matrix.toEuclideanLin G (A.d j)) := by
            have hrewrite' := congrArg
              (fun v : Point ↦ dotProduct (A.d (i + 1)) v) hResidual_j
            simpa [dotProduct_add, dotProduct_smul] using hrewrite'
          have hmul_zero :
              A.α j * dotProduct (A.d (i + 1)) (Matrix.toEuclideanLin G (A.d j)) = 0 := by
            linarith [hrewrite, hstepPair]
          exact (mul_eq_zero.mp hmul_zero).resolve_left hAlpha_ne
        exact ⟨hgradDir, hgradGrad, hdirGrad, hdirPairPrev, hconj⟩

/-- At each index the direction pairs with its residual as in steepest descent. -/
theorem LinearConjugateGradientMethod.direction_dot_residual
    {G : Matrix (Fin n) (Fin n) ℝ} {b : Point}
    (A : LinearConjugateGradientMethod G b) (hG : G.PosDef) (k : ℕ) :
    dotProduct (A.d k) (A.g k) = -dotProduct (A.g k) (A.g k) :=
  (prefixOrthogonalityInvariant G hG b A k).2.2.1

/-- Search directions of a linear conjugate-gradient run are pairwise G-conjugate. -/
theorem LinearConjugateGradientMethod.direction_conjugate
    {G : Matrix (Fin n) (Fin n) ℝ} {b : Point}
    (A : LinearConjugateGradientMethod G b) (hG : G.PosDef) {j k : ℕ} (hjk : j < k) :
    dotProduct (A.d k) (Matrix.toEuclideanLin G (A.d j)) = 0 :=
  (prefixOrthogonalityInvariant G hG b A k).2.2.2.2 j hjk

/-- Helper for Chapter04 Theorem 4.2.1: up to any stage, the spans of the recorded search
directions and residuals coincide. -/
theorem LinearConjugateGradientMethod.directionSubspace_eq_residualSubspace
    {G : Matrix (Fin n) (Fin n) ℝ} {b : Point}
    (A : LinearConjugateGradientMethod G b) :
    ∀ i : ℕ, A.directionSubspace i = A.residualSubspace i := by
  have residualMem :
      ∀ {i j : ℕ}, j ≤ i → A.g j ∈ A.residualSubspace i := by
    intro i j hj
    exact Submodule.subset_span ⟨⟨j, Nat.lt_succ_of_le hj⟩, rfl⟩
  have directionMem :
      ∀ {i j : ℕ}, j ≤ i → A.d j ∈ A.directionSubspace i := by
    intro i j hj
    exact Submodule.subset_span ⟨⟨j, Nat.lt_succ_of_le hj⟩, rfl⟩
  have residualMono :
      ∀ {i j : ℕ}, i ≤ j → A.residualSubspace i ≤ A.residualSubspace j := by
    intro i j hij
    rw [LinearConjugateGradientMethod.residualSubspace,
      LinearConjugateGradientMethod.residualSubspace]
    refine Submodule.span_le.2 ?_
    rintro _ ⟨k, rfl⟩
    exact Submodule.subset_span
      ⟨⟨k, Nat.lt_of_lt_of_le k.is_lt (Nat.succ_le_succ hij)⟩, rfl⟩
  have directionMono :
      ∀ {i j : ℕ}, i ≤ j → A.directionSubspace i ≤ A.directionSubspace j := by
    intro i j hij
    rw [LinearConjugateGradientMethod.directionSubspace,
      LinearConjugateGradientMethod.directionSubspace]
    refine Submodule.span_le.2 ?_
    rintro _ ⟨k, rfl⟩
    exact Submodule.subset_span
      ⟨⟨k, Nat.lt_of_lt_of_le k.is_lt (Nat.succ_le_succ hij)⟩, rfl⟩
  intro i
  induction i with
  | zero =>
      apply le_antisymm
      · rw [LinearConjugateGradientMethod.directionSubspace]
        refine Submodule.span_le.2 ?_
        rintro _ ⟨j, rfl⟩
        fin_cases j
        simpa [A.direction_zero] using
          (Submodule.smul_mem (A.residualSubspace 0) (-1 : ℝ) (residualMem (i := 0) le_rfl))
      · rw [LinearConjugateGradientMethod.residualSubspace]
        refine Submodule.span_le.2 ?_
        rintro _ ⟨j, rfl⟩
        fin_cases j
        have hg0 : A.g 0 = (-1 : ℝ) • A.d 0 := by
          rw [A.direction_zero]
          simp
        simpa [hg0] using
          (Submodule.smul_mem (A.directionSubspace 0) (-1 : ℝ) (directionMem (i := 0) le_rfl))
  | succ i ih =>
      apply le_antisymm
      · rw [LinearConjugateGradientMethod.directionSubspace]
        refine Submodule.span_le.2 ?_
        rintro _ ⟨j, rfl⟩
        rcases Fin.eq_castSucc_or_eq_last j with ⟨j, rfl⟩ | rfl
        · have hdMem : A.d (Fin.castSucc j) ∈ A.directionSubspace i :=
            directionMem (i := i) (Nat.le_of_lt_succ j.is_lt)
          have hdMem' : A.d (Fin.castSucc j) ∈ A.residualSubspace i := by
            rw [← ih]
            exact hdMem
          exact residualMono (Nat.le_succ i) hdMem'
        · by_cases hgi : A.g i = 0
          · have hgNext : A.g (i + 1) = 0 :=
              LinearConjugateGradientMethod.g_eq_zero_of_terminatedAt A hgi (Nat.le_succ i)
            simp [A.direction_eq_zero_of_terminated (i + 1) hgNext]
          · have hdir : A.d (i + 1) = -A.g (i + 1) + A.β i • A.d i :=
              A.direction_eq_nonterminal i hgi
            have hgMem :
                A.g (i + 1) ∈ A.residualSubspace (i + 1) :=
              residualMem (i := i + 1) le_rfl
            have hdPrev :
                A.d i ∈ A.residualSubspace (i + 1) := by
              have hdPrev' : A.d i ∈ A.directionSubspace i :=
                directionMem (i := i) le_rfl
              have hdPrev'' : A.d i ∈ A.residualSubspace i := by
                rw [ih] at hdPrev'
                exact hdPrev'
              exact residualMono (Nat.le_succ i) hdPrev''
            simpa [hdir] using
              (Submodule.add_mem (A.residualSubspace (i + 1))
                (Submodule.smul_mem (A.residualSubspace (i + 1)) (-1 : ℝ) hgMem)
                (Submodule.smul_mem (A.residualSubspace (i + 1)) (A.β i) hdPrev))
      · rw [LinearConjugateGradientMethod.residualSubspace]
        refine Submodule.span_le.2 ?_
        rintro _ ⟨j, rfl⟩
        rcases Fin.eq_castSucc_or_eq_last j with ⟨j, rfl⟩ | rfl
        · have hgMem : A.g (Fin.castSucc j) ∈ A.residualSubspace i :=
            residualMem (i := i) (Nat.le_of_lt_succ j.is_lt)
          have hgMem' : A.g (Fin.castSucc j) ∈ A.directionSubspace i := by
            rw [ih]
            exact hgMem
          exact directionMono (Nat.le_succ i) hgMem'
        · by_cases hgi : A.g i = 0
          · have hgNext : A.g (i + 1) = 0 :=
              LinearConjugateGradientMethod.g_eq_zero_of_terminatedAt A hgi (Nat.le_succ i)
            simp [hgNext]
          · have hdir : A.d (i + 1) = -A.g (i + 1) + A.β i • A.d i :=
              A.direction_eq_nonterminal i hgi
            have hdLast :
                A.d (i + 1) ∈ A.directionSubspace (i + 1) :=
              directionMem (i := i + 1) le_rfl
            have hdPrev :
                A.d i ∈ A.directionSubspace (i + 1) :=
              directionMem (i := i + 1) (Nat.le_succ i)
            have hgRewrite :
                A.g (i + 1) = (-1 : ℝ) • A.d (i + 1) + A.β i • A.d i := by
              calc
                A.g (i + 1) = -A.d (i + 1) + A.β i • A.d i := by
                  rw [hdir]
                  abel
                _ = (-1 : ℝ) • A.d (i + 1) + A.β i • A.d i := by
                  simp
            simpa [hgRewrite] using
              (Submodule.add_mem (A.directionSubspace (i + 1))
                (Submodule.smul_mem (A.directionSubspace (i + 1)) (-1 : ℝ) hdLast)
                (Submodule.smul_mem (A.directionSubspace (i + 1)) (A.β i) hdPrev))

/-- Theorem 4.2.1 (4), including the stationary tail. -/
theorem LinearConjugateGradientMethod.residual_orthogonal
    {G : Matrix (Fin n) (Fin n) ℝ} {b : Point}
    (A : LinearConjugateGradientMethod G b) (hG : G.PosDef) {j k : ℕ} (hjk : j < k) :
    dotProduct (A.g k) (A.g j) = 0 :=
  (prefixOrthogonalityInvariant G hG b A k).2.1 j hjk

/-- Theorem 4.2.1 (6). The residual prefix spans the whole Krylov subspace,
even when an earlier residual vanishes. -/
theorem LinearConjugateGradientMethod.residualSubspace_eq_krylovSubspace
    {G : Matrix (Fin n) (Fin n) ℝ} {b : Point}
    (A : LinearConjugateGradientMethod G b) (i : ℕ) :
    A.residualSubspace i = conjugateGradientKrylovSubspace G (A.g 0) i := by
  have hstep (k : ℕ) : ∃ a : ℝ, a ≠ 0 ∧
      A.g (k + 1) = A.g k + a • G.toEuclideanLin (A.d k) := by
    by_cases hg : A.g k = 0
    · -- On the stationary tail the identity holds with any nonzero coefficient.
      refine ⟨1, one_ne_zero, ?_⟩
      simp [A.terminatedAt_mono hg (Nat.le_succ k), A.direction_eq_zero_of_terminated k hg, hg]
    · obtain ⟨_, _, hden, heq, _, hrec, hnum, _, _⟩ := A.nonterminalStep hg
      exact ⟨A.α k, heq.symm ▸ div_ne_zero hnum hden, hrec⟩
  have h := Krylov.span_eq_submodule_of_recurrence G.toEuclideanLin A.g A.d
    A.directionSubspace_eq_residualSubspace hstep (i + 1)
  simpa only [residualSubspace, conjugateGradientKrylovSubspace, Krylov.submodule,
    Matrix.toEuclideanLin, Matrix.toLpLin_pow] using h

/-- Theorem 4.2.1 (7). This equality holds at every index. -/
theorem LinearConjugateGradientMethod.directionSubspace_eq_krylovSubspace
    {G : Matrix (Fin n) (Fin n) ℝ} {b : Point}
    (A : LinearConjugateGradientMethod G b) (i : ℕ) :
    A.directionSubspace i = conjugateGradientKrylovSubspace G (A.g 0) i :=
  (A.directionSubspace_eq_residualSubspace i).trans (A.residualSubspace_eq_krylovSubspace i)

/-- Helper for Chapter04 Theorem 4.2.1: the Krylov subspace generated by `g0` is spanned by the
eigenspace components of `g0`, so its dimension is bounded by the number of distinct eigenvalues
of `G`. -/
private theorem conjugateGradientKrylovSubspace_finrank_le_distinctEigenvalueCount
    (G : Matrix (Fin n) (Fin n) ℝ) (hG : G.PosDef) (g0 : Point) (i : ℕ) :
    Module.finrank ℝ (conjugateGradientKrylovSubspace G g0 i) ≤
      posDefDistinctEigenvalueCount hG := by
  classical
  let f : Module.End ℝ Point := Matrix.toEuclideanLin G
  have hGsymm : G.IsSymm := posDef_isSymm hG
  have hfSymm : f.IsSymmetric := by
    simpa [f] using (Matrix.isSymmetric_toEuclideanLin_iff.mpr hGsymm)
  let spectralComponent : Module.End.Eigenvalues f → Point :=
    fun μ ↦ (hfSymm.diagonalization g0 μ : Point)
  let spectralSpan : Submodule ℝ Point := Submodule.span ℝ (Set.range spectralComponent)
  have hg0_decomp :
      g0 = ∑ μ : Module.End.Eigenvalues f, spectralComponent μ := by
    -- Decompose `g₀` into its distinct-eigenvalue components.
    simpa [spectralComponent] using
      (hfSymm.diagonalization_symm_apply (hfSymm.diagonalization g0))
  have hcomponent_apply :
      ∀ μ : Module.End.Eigenvalues f,
        f (spectralComponent μ) = (μ : ℝ) • spectralComponent μ := by
    intro μ
    -- Each component already lies in the eigenspace indexed by `μ`.
    exact (Module.End.mem_eigenspace_iff).mp (hfSymm.diagonalization g0 μ).property
  have hg0_mem : g0 ∈ spectralSpan := by
    -- The initial residual is a sum of those eigenspace components.
    rw [hg0_decomp]
    refine Submodule.sum_mem _ ?_
    intro μ hμ
    exact Submodule.subset_span ⟨μ, rfl⟩
  have hspectral_invariant :
      ∀ v ∈ spectralSpan, f v ∈ spectralSpan := by
    intro v hv
    -- The span is invariant because each generator is an eigenvector of `f`.
    refine
      Submodule.span_induction
        (p := fun x _ ↦ f x ∈ spectralSpan)
        ?_ ?_ ?_ ?_ hv
    · rintro _ ⟨μ, rfl⟩
      rw [hcomponent_apply μ]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨μ, rfl⟩)
    · simp
    · intro x y hx hy hx_mem hy_mem
      simpa [map_add] using Submodule.add_mem spectralSpan hx_mem hy_mem
    · intro a x hx hx_mem
      simpa [LinearMap.map_smul] using Submodule.smul_mem spectralSpan a hx_mem
  have hkrylov_mem :
      ∀ j : ℕ, Matrix.toEuclideanLin (G ^ (j : ℕ)) g0 ∈ spectralSpan := by
    intro j
    induction j with
    | zero =>
        -- The zeroth Krylov generator is the initial residual itself.
        simpa using hg0_mem
    | succ j ih =>
        -- Advancing one matrix action stays inside the eigenspace-component span.
        have hstep :
            Matrix.toEuclideanLin (G ^ (j + 1 : ℕ)) g0 =
              Matrix.toEuclideanLin G (Matrix.toEuclideanLin (G ^ (j : ℕ)) g0) := by
          -- Rewrite the next Krylov generator as one more application of `G`.
          simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, pow_succ']
        rw [hstep]
        exact hspectral_invariant (Matrix.toEuclideanLin (G ^ (j : ℕ)) g0) ih
  have hkrylov_le :
      conjugateGradientKrylovSubspace G g0 i ≤ spectralSpan := by
    -- Every Krylov generator already belongs to the spectral span.
    rw [conjugateGradientKrylovSubspace]
    refine Submodule.span_le.2 ?_
    rintro _ ⟨j, rfl⟩
    exact hkrylov_mem j
  have hspectrum_toEuclideanLin :
      spectrum ℝ f = spectrum ℝ G := by
    simpa [f] using (Matrix.spectrum_toLpLin (𝕜 := ℝ) (A := G) (p := (2 : ENNReal)))
  have hspectrum_range :
      spectrum ℝ G = Set.range (posDefEigenvalues G hG) := by
    simpa [posDefEigenvalues_def] using hG.isHermitian.spectrum_real_eq_range_eigenvalues
  let eigenvalueEquiv :
      { μ : ℝ // μ ∈ Set.range (posDefEigenvalues G hG) } ≃ Module.End.Eigenvalues f :=
    { toFun := fun μ ↦ ⟨μ.1, by
        have hμG : μ.1 ∈ spectrum ℝ G := by
          rw [hspectrum_range]
          exact μ.2
        have hμf : μ.1 ∈ spectrum ℝ f := by
          simpa [hspectrum_toEuclideanLin] using hμG
        exact (Module.End.hasEigenvalue_iff_mem_spectrum (K := ℝ) (f := f)).2 hμf⟩
      invFun := fun μ ↦ ⟨μ.1, by
        have hμf : μ.1 ∈ spectrum ℝ f :=
          (Module.End.hasEigenvalue_iff_mem_spectrum (K := ℝ) (f := f)).1 μ.2
        have hμG : μ.1 ∈ spectrum ℝ G := by
          simpa [hspectrum_toEuclideanLin] using hμf
        simpa [hspectrum_range] using hμG⟩
      left_inv := by
        intro μ
        rfl
      right_inv := by
        intro μ
        rfl }
  have hspectralSpan_finrank :
      Module.finrank ℝ spectralSpan ≤ Fintype.card (Module.End.Eigenvalues f) := by
    -- The spectral span is generated by one vector per distinct eigenvalue.
    simpa [spectralSpan, Set.finrank] using
      finrank_range_le_card (R := ℝ) (b := spectralComponent)
  have hcount :
      Fintype.card (Module.End.Eigenvalues f) = posDefDistinctEigenvalueCount hG := by
    calc
      Fintype.card (Module.End.Eigenvalues f) = Nat.card (Module.End.Eigenvalues f) := by
        rw [Nat.card_eq_fintype_card]
      _ = Nat.card { μ : ℝ // μ ∈ Set.range (posDefEigenvalues G hG) } := by
        exact (Nat.card_congr eigenvalueEquiv).symm
      _ = posDefDistinctEigenvalueCount hG := by
        simp [posDefDistinctEigenvalueCount]
  calc
    Module.finrank ℝ (conjugateGradientKrylovSubspace G g0 i) ≤ Module.finrank ℝ spectralSpan := by
      exact Submodule.finrank_mono hkrylov_le
    _ ≤ Fintype.card (Module.End.Eigenvalues f) := hspectralSpan_finrank
    _ = posDefDistinctEigenvalueCount hG := hcount

/-- Helper for Chapter04 Theorem 4.2.1: a linear conjugate-gradient run has a first terminating
index bounded by the distinct-eigenvalue count of `G`. -/
theorem firstTerminatingIndex_exists_le_distinctEigenvalueCount
    (G : Matrix (Fin n) (Fin n) ℝ) (hG : G.PosDef) (b : Point)
    (A : LinearConjugateGradientMethod G b) :
    ∃ k : ℕ, k ≤ posDefDistinctEigenvalueCount hG ∧ A.IsFirstTerminatingIndex k := by
  set m := posDefDistinctEigenvalueCount hG
  have residualMem :
      ∀ {i j : ℕ}, j ≤ i → A.g j ∈ A.residualSubspace i := by
    intro i j hj
    exact Submodule.subset_span ⟨⟨j, Nat.lt_succ_of_le hj⟩, rfl⟩
  have hkrylovBound :
      Module.finrank ℝ (conjugateGradientKrylovSubspace G (A.g 0) m) ≤ m := by
    simpa [m] using
      conjugateGradientKrylovSubspace_finrank_le_distinctEigenvalueCount G hG (A.g 0) m
  have hExistsTerminating : ∃ k : ℕ, k ≤ m ∧ A.g k = 0 := by
    by_contra hNoTerm
    have hActive : ∀ t : ℕ, t ≤ m → A.g t ≠ 0 := by
      intro t ht hgt
      apply hNoTerm
      exact ⟨t, ht, hgt⟩
    have hResidualLe :
        A.residualSubspace m ≤ conjugateGradientKrylovSubspace G (A.g 0) m :=
      (A.residualSubspace_eq_krylovSubspace m).le
    have hLin :
        LinearIndependent ℝ (fun j : Fin (m + 1) ↦ A.g j) := by
      -- An active prefix gives pairwise orthogonal nonzero residuals.
      refine linearIndependent_of_ne_zero_of_inner_eq_zero ?_ ?_
      · intro j
        exact hActive j (Nat.le_of_lt_succ j.is_lt)
      · intro j k hjk
        rcases lt_or_gt_of_ne hjk with hjk' | hkj'
        · simpa [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] using
            (prefixOrthogonalityInvariant G hG b A k).2.1 j hjk'
        · simpa [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] using
            (prefixOrthogonalityInvariant G hG b A j).2.1 k hkj'
    have hResidualFinrank :
        Module.finrank ℝ (A.residualSubspace m) = m + 1 := by
      -- Those `m + 1` orthogonal residuals form a basis of the active residual span.
      rw [LinearConjugateGradientMethod.residualSubspace]
      simpa using finrank_span_eq_card hLin
    have hKrylovGe :
        m + 1 ≤ Module.finrank ℝ (conjugateGradientKrylovSubspace G (A.g 0) m) := by
      -- The active residual span injects into the matching Krylov space.
      simpa [hResidualFinrank] using Submodule.finrank_mono hResidualLe
    exact (Nat.not_succ_le_self m) <| le_trans hKrylovGe hkrylovBound
  refine ⟨Nat.find hExistsTerminating, (Nat.find_spec hExistsTerminating).1, ?_⟩
  refine ⟨(Nat.find_spec hExistsTerminating).2, ?_⟩
  intro t ht hterm
  have hkLe : Nat.find hExistsTerminating ≤ m :=
    (Nat.find_spec hExistsTerminating).1
  have htLe : t ≤ m :=
    Nat.le_trans (Nat.le_of_lt ht) hkLe
  -- Minimality of `Nat.find` rules out any earlier terminating stage.
  exact (Nat.not_le_of_lt ht) <|
    Nat.find_min' hExistsTerminating ⟨htLe, hterm⟩

end

section

variable {n : ℕ}

local notation "Point" => ConjugateGradientPoint n

/-- Chapter04 Theorem 4.2.1 (1): for a positive-definite quadratic function, the linear
conjugate-gradient recurrence terminates by the canonical bound
`m := posDefDistinctEigenvalueCount hG`, where `m` is the number of distinct eigenvalues of
`G`. -/
theorem linearConjugateGradient_terminatesBy_distinctEigenvalueCount
    (G : Matrix (Fin n) (Fin n) ℝ) (hG : G.PosDef) (b : Point)
    (A : LinearConjugateGradientMethod G b) :
    ∃ k : ℕ, k ≤ posDefDistinctEigenvalueCount hG ∧ A.IsFirstTerminatingIndex k :=
  firstTerminatingIndex_exists_le_distinctEigenvalueCount G hG b A

end
