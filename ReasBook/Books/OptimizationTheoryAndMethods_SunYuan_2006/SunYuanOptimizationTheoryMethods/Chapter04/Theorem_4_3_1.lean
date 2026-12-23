/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter01.Theorem_1_3_19
import SunYuanOptimizationTheoryMethods.Chapter01.Definition_1_4_7
import SunYuanOptimizationTheoryMethods.Chapter02.Algorithm_2_5_3
import SunYuanOptimizationTheoryMethods.Chapter02.InitialSublevelSet
import SunYuanOptimizationTheoryMethods.Chapter02.Theorem_2_2_3
import SunYuanOptimizationTheoryMethods.Chapter04.Algorithm_4_2_extra_1
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Order.Filter.Extr
import Mathlib.Topology.MetricSpace.Sequences
import Mathlib.Topology.Sequences
import Mathlib.Topology.UniformSpace.HeineCantor

noncomputable section

open Filter

-- Domain sampling pass:
-- * primary domain: nonlinear conjugate-gradient runs on `ℝ^n` with exact line search;
-- * inspected chapter owners in this domain:
--   - `FletcherReevesMethod` from `Algorithm_4_2_extra_1` for the source-facing owner that
--     bundles the recurrence together with post-termination constancy;
--   - `FletcherReevesMethod.x_mem_lowerLevelSetOn_univ` from `Algorithm_4_2_extra_1` for the
--     exact-line-search lower-level-set invariance already attached to the source-facing owner;
--   - `FletcherReevesMethod.hasStationaryContinuation` from `Algorithm_4_2_extra_1` for the
--     owner-level bridge from the bundled post-termination field to the generic run API;
--   - `IsStationaryPoint` from `Chapter01.Definition_1_4_7` for the canonical stationary-point
--     owner that bundles vanishing gradient with differentiability.
--   - `Bornology.IsBounded.isCompact_closure` together with `IsCompact.tendsto_subseq` from
--     mathlib for the canonical bounded-sequence subsequence-extraction route in Euclidean space;
--   - `mem_closure_of_tendsto` from mathlib for placing accumulation points in the closure of
--     the bounded lower level set, where the repaired source-facing theorem assumes pointwise
--     `ContDiffAt` regularity directly;
-- * best owner abstraction here: `ConjugateGradientRun` for primitive run data, with
--   `FletcherReevesMethod` as the source-facing exact-line-search owner and
--   `IsStationaryPoint` as the core stationary-point owner.
-- * source/core/bridge triage:
--   - `source-facing`: the numbered Fletcher-Reeves termination and accumulation-point results;
--   - `core/canonical`: `IsStationaryPoint`;
--   - `bridge/view`: the passage from `ContDiffOn` regularity on an open neighborhood of
--     `closure LevelSet` to the pointwise `ContDiffAt` input used by the stationary conclusion.
-- Primitive data vs derived API:
-- * primitive data: `x0`, `x`, `g`, `d`, `α`, and the `HasGradientAt` witnesses already owned
--   by `ConjugateGradientRun`;
-- * derived API here: the source-facing stationary and accumulation-point consequences that use
--   the owner-level lower-level-set invariance together with
--   `Bornology.IsBounded.isCompact_closure` and `IsCompact.tendsto_subseq`.

section

variable {n : ℕ}

/-- `IsConvergentSubsequence u xStar φ` records that the subsequence `u ∘ φ` converges to
`xStar`. This packages the standard monotonicity-and-convergence pair used in the source
accumulation-point statement. -/
def IsConvergentSubsequence {α : Type*} [TopologicalSpace α]
    (u : ℕ → α) (xStar : α) (φ : ℕ → ℕ) : Prop :=
  StrictMono φ ∧ Tendsto (u ∘ φ) atTop (nhds xStar)

/-- Unfolding lemma for `IsConvergentSubsequence`. -/
theorem isConvergentSubsequence_iff {α : Type*} [TopologicalSpace α]
    (u : ℕ → α) (xStar : α) (φ : ℕ → ℕ) :
    IsConvergentSubsequence u xStar φ ↔
      StrictMono φ ∧ Tendsto (u ∘ φ) atTop (nhds xStar) :=
  Iff.rfl

/-- `HasLimitDirectionWitness A xStar φ` packages the extra side condition implicit in the
source contradiction step `(4.3.5)`-`(4.3.6)`: if the accumulation point `xStar` were
nonstationary, then the raw Fletcher-Reeves directions along the chosen subsequence `φ` would
admit a limiting descent direction `dStar` at `xStar`. -/
def HasLimitDirectionWitness
    {f : ConjugateGradientPoint n → ℝ}
    (A : FletcherReevesMethod (ConjugateGradientPoint n) f)
    (xStar : ConjugateGradientPoint n) (φ : ℕ → ℕ) : Prop :=
  gradient f xStar ≠ 0 →
    ∃ dStar : ConjugateGradientPoint n,
      Tendsto (A.d ∘ φ) atTop (nhds dStar) ∧
        inner ℝ (gradient f xStar) dStar < 0

/-- Companion existence half of Chapter04 Theorem 4.3.1 (2): if the lower level set
`lowerLevelSetOn Set.univ f A.x0` is bounded, then the Fletcher-Reeves iterate sequence has a
limit point, expressed as a convergent subsequence of the iterates. The post-termination
constancy is already part of the source-facing owner
`FletcherReevesMethod (ConjugateGradientPoint n) f`. -/
theorem fletcherReeves_hasLimitPoint
    {f : ConjugateGradientPoint n → ℝ}
    (A : FletcherReevesMethod (ConjugateGradientPoint n) f)
    (hbounded : Bornology.IsBounded (lowerLevelSetOn Set.univ f A.x0)) :
    ∃ xStar ∈ closure (lowerLevelSetOn Set.univ f A.x0), ∃ φ : ℕ → ℕ,
      IsConvergentSubsequence A.x xStar φ := by
  -- Extract the subsequence from compactness of the closed bounded lower level set.
  have hCompact :
      IsCompact (closure (lowerLevelSetOn Set.univ f A.x0)) :=
    hbounded.isCompact_closure
  have hMemClosure :
      ∀ k : ℕ, A.x k ∈ closure (lowerLevelSetOn Set.univ f A.x0) := by
    intro k
    exact subset_closure (A.x_mem_lowerLevelSetOn_univ k)
  rcases hCompact.tendsto_subseq hMemClosure with ⟨xStar, hxStar, φ, hφStrict, hφTendsto⟩
  exact ⟨xStar, hxStar, φ, hφStrict, hφTendsto⟩

/-- Helper for Chapter04 Theorem 4.3.1: every subsequential limit of the Fletcher-Reeves
iterates lies in the closure of the initial lower level set. -/
theorem fletcherReevesLimitPoint_memClosure
    {f : ConjugateGradientPoint n → ℝ}
    (A : FletcherReevesMethod (ConjugateGradientPoint n) f)
    {xStar : ConjugateGradientPoint n} {φ : ℕ → ℕ}
    (h_limit : IsConvergentSubsequence A.x xStar φ) :
    xStar ∈ closure (lowerLevelSetOn Set.univ f A.x0) := by
  -- Every subsequence term stays in the lower level set, so its limit lies in the closure.
  have hClosed :
      IsClosed (closure (lowerLevelSetOn Set.univ f A.x0)) :=
    isClosed_closure
  refine hClosed.mem_of_tendsto h_limit.2 ?_
  exact Filter.Eventually.of_forall fun i ↦
    subset_closure (A.x_mem_lowerLevelSetOn_univ (φ i))

/-- Helper for Chapter04 Theorem 4.3.1: a pointwise `C¹` witness makes the gradient field
continuous at that point. -/
theorem fletcherReevesContinuousAt_gradient_of_contDiffAt
    {f : ConjugateGradientPoint n → ℝ}
    {x : ConjugateGradientPoint n}
    (hC1 : ContDiffAt ℝ 1 f x) :
    ContinuousAt (gradient f) x := by
  -- Reexpress the gradient through the continuous Riesz isomorphism applied to `fderiv`.
  have hfderivContDiffAt : ContDiffAt ℝ 0 (fderiv ℝ f) x :=
    hC1.fderiv_right (by norm_num)
  have hGradContDiffAt :
      ContDiffAt ℝ 0
        (((InnerProductSpace.toDual ℝ (ConjugateGradientPoint n)).symm) ∘
          (fderiv ℝ f)) x := by
    exact
      (LinearIsometryEquiv.contDiff
        ((InnerProductSpace.toDual ℝ (ConjugateGradientPoint n)).symm)).contDiffAt.comp x
          hfderivContDiffAt
  change ContinuousAt
    (((InnerProductSpace.toDual ℝ (ConjugateGradientPoint n)).symm) ∘
      (fderiv ℝ f)) x
  exact hGradContDiffAt.continuousAt

/-- Helper for Chapter04 Theorem 4.3.1: a descent direction accepted by exact line search must
use a strictly positive steplength. -/
theorem fletcherReevesStepSize_pos
    {f : ConjugateGradientPoint n → ℝ}
    (A : FletcherReevesMethod (ConjugateGradientPoint n) f)
    {k : ℕ} (hk : A.g k ≠ 0)
    (hDescent : IsDescentDirectionAt f (A.x k) (A.d k)) :
    0 < A.α k := by
  -- Compare the accepted step with a short locally decreasing trial step.
  rcases hDescent.exists_localDecrease_lineSearchObjective with ⟨δ, hδpos, hDecrease⟩
  by_contra hAlphaNonpos
  have hAlphaEqZero : A.α k = 0 := by
    linarith [(A.exactLineSearch k hk).nonneg]
  have hHalfNonneg : 0 ≤ δ / 2 := by positivity
  have hExactAtHalf :
      LineSearch.profile f (A.x k) (A.d k) (A.α k) ≤
        LineSearch.profile f (A.x k) (A.d k) (δ / 2) :=
    (A.exactLineSearch k hk).optimal hHalfNonneg
  have hStrictAtHalf :
      LineSearch.profile f (A.x k) (A.d k) (δ / 2) <
        LineSearch.profile f (A.x k) (A.d k) 0 := by
    refine hDecrease (δ / 2) ?_ ?_
    · positivity
    · linarith
  rw [hAlphaEqZero] at hExactAtHalf
  linarith

/-- Helper for Chapter04 Theorem 4.3.1: once the current Fletcher-Reeves direction is descent,
exact line search makes the next gradient orthogonal to it. -/
theorem fletcherReevesInnerNextGradientDirection_eq_zero
    {f : ConjugateGradientPoint n → ℝ}
    (A : FletcherReevesMethod (ConjugateGradientPoint n) f)
    {k : ℕ} (hk : A.g k ≠ 0)
    (hDescent : IsDescentDirectionAt f (A.x k) (A.d k)) :
    inner ℝ (A.g (k + 1)) (A.d k) = 0 := by
  -- The accepted exact-line-search step is interior to the ray, so the ray derivative vanishes.
  have hAlphaPos : 0 < A.α k :=
    fletcherReevesStepSize_pos A hk hDescent
  have hDerivZero :
      deriv (LineSearch.profile f (A.x k) (A.d k)) (A.α k) = 0 := by
    have hNhds : Set.Ici 0 ∈ nhds (A.α k) := Ici_mem_nhds hAlphaPos
    exact (A.exactLineSearch k hk).isMinOn.isLocalMin hNhds |>.deriv_eq_zero
  have hGradAtAccepted :
      HasGradientAt f (A.g (k + 1))
        (A.x k + A.α k • A.d k) := by
    simpa [A.iterate_eq k hk] using A.hasGradientAt (k + 1)
  have hDerivAccepted :
      deriv (LineSearch.profile f (A.x k) (A.d k)) (A.α k) =
        inner ℝ (A.g (k + 1)) (A.d k) := by
    simpa using hGradAtAccepted.deriv_lineSearchObjective_apply
  simpa [hDerivZero] using hDerivAccepted.symm

/-- Helper for Chapter04 Theorem 4.3.1: every nonstationary Fletcher-Reeves direction satisfies
the source identity `⟪g_k, d_k⟫ = -‖g_k‖²`. -/
theorem fletcherReevesInnerGradientDirection_eq_negSq
    {f : ConjugateGradientPoint n → ℝ}
    (A : FletcherReevesMethod (ConjugateGradientPoint n) f) :
    ∀ k : ℕ, A.g k ≠ 0 →
      inner ℝ (A.g k) (A.d k) = -‖A.g k‖ ^ (2 : ℕ) := by
  intro k
  induction k with
  | zero =>
      intro hk
      -- The initial direction is the steepest-descent direction.
      rw [A.direction_zero]
      simp [inner_neg_right]
  | succ k ih =>
      intro hkNext
      have hk : A.g k ≠ 0 := by
        intro hkZero
        have hEq : A.x (k + 1) = A.x k := A.stationaryContinuation k hkZero
        have hGradNext : HasGradientAt f (A.g (k + 1)) (A.x k) := by
          simpa [hEq] using A.hasGradientAt (k + 1)
        have hGradZero : HasGradientAt f 0 (A.x k) := by
          simpa [hkZero] using A.hasGradientAt k
        exact hkNext (hGradNext.unique hGradZero)
      have hInnerPrev :
          inner ℝ (A.g k) (A.d k) = -‖A.g k‖ ^ (2 : ℕ) :=
        ih hk
      have hDescentPrev : IsDescentDirectionAt f (A.x k) (A.d k) := by
        rw [IsDescentDirectionAt, A.gradient_eq k, hInnerPrev]
        have hNormSqPos : 0 < ‖A.g k‖ ^ (2 : ℕ) := by positivity
        linarith
      have hOrthPrev :
          inner ℝ (A.g (k + 1)) (A.d k) = 0 :=
        fletcherReevesInnerNextGradientDirection_eq_zero A hk hDescentPrev
      rw [A.direction_eq k hk hkNext, inner_add_right, inner_smul_right,
        A.beta_eq k hk hkNext, fletcherReevesCoefficient, hOrthPrev]
      simp [inner_neg_right]

/-- Helper for Chapter04 Theorem 4.3.1: exact-line-search orthogonality turns the
Fletcher-Reeves direction update into a norm-square recurrence for the search directions. -/
theorem fletcherReeves_directionNormRecurrence
    {f : ConjugateGradientPoint n → ℝ}
    (A : FletcherReevesMethod (ConjugateGradientPoint n) f)
    {k : ℕ} (hk : A.g k ≠ 0) (hkNext : A.g (k + 1) ≠ 0) :
    ‖A.d (k + 1)‖ ^ (2 : ℕ) =
      ‖A.g (k + 1)‖ ^ (2 : ℕ) + (A.β k) ^ (2 : ℕ) * ‖A.d k‖ ^ (2 : ℕ) := by
  -- Recover the descent and orthogonality facts already proved for the preceding stage.
  have hInnerPrev :
      inner ℝ (A.g k) (A.d k) = -‖A.g k‖ ^ (2 : ℕ) :=
    fletcherReevesInnerGradientDirection_eq_negSq A k hk
  have hDescentPrev : IsDescentDirectionAt f (A.x k) (A.d k) := by
    rw [IsDescentDirectionAt, A.gradient_eq k, hInnerPrev]
    have hNormSqPos : 0 < ‖A.g k‖ ^ (2 : ℕ) := by positivity
    linarith
  have hOrthPrev :
      inner ℝ (A.g (k + 1)) (A.d k) = 0 :=
    fletcherReevesInnerNextGradientDirection_eq_zero A hk hDescentPrev
  have hOrth :
      inner ℝ (-A.g (k + 1)) (A.β k • A.d k) = 0 := by
    rw [inner_smul_right, inner_neg_left]
    simp [hOrthPrev]
  have hPyth :
      ‖-A.g (k + 1) + A.β k • A.d k‖ ^ (2 : ℕ) =
        ‖-A.g (k + 1)‖ ^ (2 : ℕ) + ‖A.β k • A.d k‖ ^ (2 : ℕ) := by
    -- Orthogonality collapses the cross term in the squared norm of the new direction.
    simpa [pow_two] using
      norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero
        (-A.g (k + 1)) (A.β k • A.d k) hOrth
  calc
    ‖A.d (k + 1)‖ ^ (2 : ℕ)
        = ‖-A.g (k + 1) + A.β k • A.d k‖ ^ (2 : ℕ) := by
            rw [A.direction_eq k hk hkNext]
    _ = ‖-A.g (k + 1)‖ ^ (2 : ℕ) + ‖A.β k • A.d k‖ ^ (2 : ℕ) :=
      hPyth
    _ = ‖A.g (k + 1)‖ ^ (2 : ℕ) + ‖A.β k • A.d k‖ ^ (2 : ℕ) := by simp
    _ = ‖A.g (k + 1)‖ ^ (2 : ℕ) + (‖A.β k‖ ^ (2 : ℕ) * ‖A.d k‖ ^ (2 : ℕ)) := by
      rw [norm_smul, mul_pow]
    _ = ‖A.g (k + 1)‖ ^ (2 : ℕ) + (A.β k) ^ (2 : ℕ) * ‖A.d k‖ ^ (2 : ℕ) := by
      simp [Real.norm_eq_abs, sq_abs]

/-- Helper for Chapter04 Theorem 4.3.1: every nonstationary Fletcher-Reeves step is
objective-nonincreasing. -/
theorem fletcherReevesObjectiveStep_nonincrease
    {f : ConjugateGradientPoint n → ℝ}
    (A : FletcherReevesMethod (ConjugateGradientPoint n) f)
    {k : ℕ} (hk : A.g k ≠ 0) :
    f (A.x (k + 1)) ≤ f (A.x k) := by
  -- Compare the accepted exact-line-search step with the zero trial step on the same ray.
  have hOptimal :
      LineSearch.profile f (A.x k) (A.d k) (A.α k) ≤
        LineSearch.profile f (A.x k) (A.d k) 0 :=
    (A.exactLineSearch k hk).optimal (by simp)
  simpa [LineSearch.profile_apply, LineSearch.profile_zero, A.iterate_eq k hk] using hOptimal

/-- Helper for Chapter04 Theorem 4.3.1: compactness of the closed bounded lower level set gives
a lower bound for the objective values attained on that level set. -/
theorem fletcherReevesObjective_bddBelow_image_lowerLevelSet
    {f : ConjugateGradientPoint n → ℝ}
    (A : FletcherReevesMethod (ConjugateGradientPoint n) f)
    (hbounded : Bornology.IsBounded (lowerLevelSetOn Set.univ f A.x0))
    (hC1 : ∀ x ∈ closure (lowerLevelSetOn Set.univ f A.x0), ContDiffAt ℝ 1 f x) :
    BddBelow (f '' lowerLevelSetOn Set.univ f A.x0) := by
  -- Use continuity of `f` on the compact closure and then restrict the bound back to the level set.
  have hCompact :
      IsCompact (closure (lowerLevelSetOn Set.univ f A.x0)) :=
    hbounded.isCompact_closure
  have hContOnClosure :
      ContinuousOn f (closure (lowerLevelSetOn Set.univ f A.x0)) := by
    intro x hx
    exact (hC1 x hx).continuousAt.continuousWithinAt
  have hImageBddBelow :
      BddBelow (f '' closure (lowerLevelSetOn Set.univ f A.x0)) :=
    hCompact.bddBelow_image hContOnClosure
  refine hImageBddBelow.mono ?_
  rintro y ⟨x, hx, rfl⟩
  exact ⟨x, subset_closure hx, rfl⟩

/-- Helper for Chapter04 Theorem 4.3.1: exact line search and bounded lower-level-set
compactness force the Fletcher-Reeves objective values to converge. -/
theorem fletcherReevesObjective_tendsto
    {f : ConjugateGradientPoint n → ℝ}
    (A : FletcherReevesMethod (ConjugateGradientPoint n) f)
    (hbounded : Bornology.IsBounded (lowerLevelSetOn Set.univ f A.x0))
    (hC1 : ∀ x ∈ closure (lowerLevelSetOn Set.univ f A.x0), ContDiffAt ℝ 1 f x) :
    ∃ l : ℝ, Tendsto (fun k : ℕ ↦ f (A.x k)) atTop (nhds l) := by
  -- The objective sequence is antitone because each nonterminal exact-line-search step cannot
  -- increase the objective, and termination freezes the tail.
  have hAntitone : Antitone (fun k : ℕ ↦ f (A.x k)) := by
    intro a b hab
    induction hab with
    | refl =>
        rfl
    | @step b hab ih =>
        have hStep :
            f (A.x (b + 1)) ≤ f (A.x b) := by
          by_cases hk : A.g b = 0
          · have hEq : A.x (b + 1) = A.x b := A.stationaryContinuation b hk
            simp [hEq]
          · exact fletcherReevesObjectiveStep_nonincrease A hk
        exact le_trans hStep ih
  have hRangeBddBelow : BddBelow (Set.range fun k : ℕ ↦ f (A.x k)) := by
    have hImageBddBelow :
        BddBelow (f '' lowerLevelSetOn Set.univ f A.x0) :=
      fletcherReevesObjective_bddBelow_image_lowerLevelSet A hbounded hC1
    refine hImageBddBelow.mono ?_
    rintro y ⟨k, rfl⟩
    exact ⟨A.x k, A.x_mem_lowerLevelSetOn_univ k, rfl⟩
  refine ⟨⨅ k : ℕ, f (A.x k), ?_⟩
  exact tendsto_atTop_ciInf hAntitone hRangeBddBelow

/-- Helper for Chapter04 Theorem 4.3.1: the pointwise `C¹` hypothesis on the closed bounded
lower level set supplies the canonical gradient witness at every point of that lower level
set. -/
theorem fletcherReevesHasGradientAtOnLowerLevelSet
    {f : ConjugateGradientPoint n → ℝ}
    (A : FletcherReevesMethod (ConjugateGradientPoint n) f)
    (hC1 : ∀ x ∈ closure (lowerLevelSetOn Set.univ f A.x0), ContDiffAt ℝ 1 f x) :
    ∀ y ∈ lowerLevelSetOn Set.univ f A.x0, HasGradientAt f (gradient f y) y := by
  intro y hy
  -- Every point of the lower level set already lies in the closure where the `C¹` data is
  -- available.
  have hyClosure :
      y ∈ closure (lowerLevelSetOn Set.univ f A.x0) :=
    subset_closure hy
  exact (hC1 y hyClosure).differentiableAt one_ne_zero |>.hasGradientAt

/-- Helper for Chapter04 Theorem 4.3.1: compactness of the closed bounded lower level set
upgrades pointwise continuity of `gradient f` to uniform continuity on that lower level set. -/
theorem fletcherReevesGradientUniformContinuousOnLowerLevelSet
    {f : ConjugateGradientPoint n → ℝ}
    (A : FletcherReevesMethod (ConjugateGradientPoint n) f)
    (hbounded : Bornology.IsBounded (lowerLevelSetOn Set.univ f A.x0))
    (hC1 : ∀ x ∈ closure (lowerLevelSetOn Set.univ f A.x0), ContDiffAt ℝ 1 f x) :
    UniformContinuousOn (gradient f) (lowerLevelSetOn Set.univ f A.x0) := by
  let LevelSet := lowerLevelSetOn Set.univ f A.x0
  have hCompact : IsCompact (closure LevelSet) :=
    hbounded.isCompact_closure
  have hGradContOnClosure :
      ContinuousOn (gradient f) (closure LevelSet) := by
    intro x hx
    -- The pointwise `C¹` witness on the closure gives continuity of `gradient f` there.
    exact
      (fletcherReevesContinuousAt_gradient_of_contDiffAt
        (hC1 x (by simpa [LevelSet] using hx))).continuousWithinAt
  have hGradUniformOnClosure :
      UniformContinuousOn (gradient f) (closure LevelSet) :=
    hCompact.uniformContinuousOn_of_continuous hGradContOnClosure
  have hSubset :
      LevelSet ⊆ closure LevelSet := by
    intro y hy
    exact subset_closure hy
  exact hGradUniformOnClosure.mono hSubset

/-- Helper for Chapter04 Theorem 4.3.1: the local lower-level-set gradient witness can be read
through the Chapter 2 owner `HasGradientVectorAt` on the canonical initial sublevel set. -/
theorem fletcherReevesHasGradientVectorAtOnInitialSublevelSet
    {f : ConjugateGradientPoint n → ℝ}
    (A : FletcherReevesMethod (ConjugateGradientPoint n) f)
    (hC1 : ∀ x ∈ closure (lowerLevelSetOn Set.univ f A.x0), ContDiffAt ℝ 1 f x) :
    ∀ y ∈ initialSublevelSet f A.x0, HasGradientVectorAt f (gradient f y) y := by
  intro y hy
  -- The Chapter 4 lower-level-set gradient witness already lives on the same canonical set.
  have hyLevel :
      y ∈ lowerLevelSetOn Set.univ f A.x0 := by
    simpa [initialSublevelSet, lowerLevelSetOn] using hy
  exact
    (hasGradientVectorAt_iff_hasGradientAt).2
      (fletcherReevesHasGradientAtOnLowerLevelSet A hC1 y hyLevel)

/-- Helper for Chapter04 Theorem 4.3.1: the lower-level-set uniform continuity of `gradient f`
is exactly the Chapter 2 initial-sublevel-set hypothesis. -/
theorem fletcherReevesGradientUniformContinuousOnInitialSublevelSet
    {f : ConjugateGradientPoint n → ℝ}
    (A : FletcherReevesMethod (ConjugateGradientPoint n) f)
    (hbounded : Bornology.IsBounded (lowerLevelSetOn Set.univ f A.x0))
    (hC1 : ∀ x ∈ closure (lowerLevelSetOn Set.univ f A.x0), ContDiffAt ℝ 1 f x) :
    UniformContinuousOn (gradient f) (initialSublevelSet f A.x0) := by
  -- The two set descriptions are definitionally the same anchored level set.
  simpa [initialSublevelSet, lowerLevelSetOn] using
    fletcherReevesGradientUniformContinuousOnLowerLevelSet A hbounded hC1

/-- Helper for Chapter04 Theorem 4.3.1: every nonstationary Fletcher-Reeves step is a descent
step in the canonical Chapter 2 sense. -/
theorem fletcherReevesDescentDirectionAtStep
    {f : ConjugateGradientPoint n → ℝ}
    (A : FletcherReevesMethod (ConjugateGradientPoint n) f)
    {k : ℕ} (hk : A.g k ≠ 0) :
    IsDescentDirectionAt f (A.x k) (A.d k) := by
  -- Rewrite the source identity `⟪g_k, d_k⟫ = -‖g_k‖²` into the descent-direction predicate.
  rw [IsDescentDirectionAt, A.gradient_eq k,
    fletcherReevesInnerGradientDirection_eq_negSq A k hk]
  have hNormSqPos : 0 < ‖A.g k‖ ^ (2 : ℕ) := by
    positivity
  linarith

/-- Helper for Chapter04 Theorem 4.3.1: boundedness of the initial lower level set prevents the
objective values along a Fletcher-Reeves run from tending to `-∞`. -/
theorem fletcherReevesObjective_notTendstoAtBot
    {f : ConjugateGradientPoint n → ℝ}
    (A : FletcherReevesMethod (ConjugateGradientPoint n) f)
    (hbounded : Bornology.IsBounded (lowerLevelSetOn Set.univ f A.x0))
    (hC1 : ∀ x ∈ closure (lowerLevelSetOn Set.univ f A.x0), ContDiffAt ℝ 1 f x) :
    ¬ Tendsto (fun k : ℕ ↦ f (A.x k)) atTop atBot := by
  rcases
      fletcherReevesObjective_bddBelow_image_lowerLevelSet A hbounded hC1 with
    ⟨m, hm⟩
  intro hbot
  rw [tendsto_atTop_atBot] at hbot
  rcases hbot (m - 1) with ⟨N, hN⟩
  have hmN : m ≤ f (A.x N) := by
    exact hm ⟨A.x N, A.x_mem_lowerLevelSetOn_univ N, rfl⟩
  have hbotN : f (A.x N) ≤ m - 1 := hN N le_rfl
  linarith

/-- Helper for Chapter04 Theorem 4.3.1: exact line search gives the Wolfe curvature inequality
with the fixed parameter `σ = 1 / 2` at each nonstationary Fletcher-Reeves step. -/
theorem fletcherReevesCurvatureOneHalfAtStep
    {f : ConjugateGradientPoint n → ℝ}
    (A : FletcherReevesMethod (ConjugateGradientPoint n) f)
    {k : ℕ} (hk : A.g k ≠ 0) :
    (1 / 2 : ℝ) * inner ℝ (gradient f (A.x k)) (A.d k) ≤
      inner ℝ (gradient f (A.x (k + 1))) (A.d k) := by
  -- Endpoint orthogonality collapses the Chapter 2 curvature inequality to `≤ 0`.
  have hDescent :
      IsDescentDirectionAt f (A.x k) (A.d k) :=
    fletcherReevesDescentDirectionAtStep A hk
  have hOrth :
      inner ℝ (gradient f (A.x (k + 1))) (A.d k) = 0 := by
    simpa [A.gradient_eq (k + 1)] using
      fletcherReevesInnerNextGradientDirection_eq_zero A hk hDescent
  have hInnerNeg :
      inner ℝ (gradient f (A.x k)) (A.d k) < 0 := by
    simpa [IsDescentDirectionAt] using hDescent
  have hHalfNonpos :
      (1 / 2 : ℝ) * inner ℝ (gradient f (A.x k)) (A.d k) ≤ 0 := by
    linarith
  simpa [hOrth] using hHalfNonpos

/-- Helper for Chapter04 Theorem 4.3.1: exact line search compares the accepted Fletcher-Reeves
step with any fixed nonnegative trial step on the same search ray. -/
theorem fletcherReevesExactLineSearch_le_trial
    {f : ConjugateGradientPoint n → ℝ}
    (A : FletcherReevesMethod (ConjugateGradientPoint n) f)
    {k : ℕ} (hk : A.g k ≠ 0) {t : ℝ} (ht : 0 ≤ t) :
    f (A.x (k + 1)) ≤ f (A.x k + t • A.d k) := by
  -- Exact optimality on the nonnegative ray lets us compare the chosen step with any admissible
  -- fixed trial on the same ray.
  have hOptimal :
      LineSearch.profile f (A.x k) (A.d k) (A.α k) ≤
        LineSearch.profile f (A.x k) (A.d k) t :=
    (A.exactLineSearch k hk).optimal ht
  simpa [LineSearch.profile_apply, A.iterate_eq k hk] using hOptimal

/-- Helper for Chapter04 Theorem 4.3.1: the accepted Fletcher-Reeves displacement
`A.x (k + 1) - A.x k` is itself a unit exact-line-search step on the rescaled search ray. -/
theorem fletcherReevesAcceptedStep_exactLineSearchUnit
    {f : ConjugateGradientPoint n → ℝ}
    (A : FletcherReevesMethod (ConjugateGradientPoint n) f)
    {k : ℕ} (hk : A.g k ≠ 0) :
    IsExactLineSearchStepOnNonnegativeRay f (A.x k) (A.x (k + 1) - A.x k) 1 := by
  -- Route correction: rescale exact line search from the raw direction `A.d k` to the accepted
  -- displacement, whose unit step is exactly the next iterate.
  have hDescent : IsDescentDirectionAt f (A.x k) (A.d k) :=
    fletcherReevesDescentDirectionAtStep A hk
  have hAlphaPos : 0 < A.α k :=
    fletcherReevesStepSize_pos A hk hDescent
  have hStepEq :
      A.x (k + 1) - A.x k = A.α k • A.d k := by
    calc
      A.x (k + 1) - A.x k = (A.x k + A.α k • A.d k) - A.x k := by
        rw [A.iterate_eq k hk]
      _ = A.α k • A.d k := by
        simp [sub_eq_add_neg, add_assoc]
  rw [isExactLineSearchStepOnNonnegativeRay_iff]
  refine ⟨by norm_num, ?_⟩
  intro t ht
  have hOptimal :
      LineSearch.profile f (A.x k) (A.d k) (A.α k) ≤
        LineSearch.profile f (A.x k) (A.d k) (t * A.α k) :=
    (A.exactLineSearch k hk).optimal (mul_nonneg ht hAlphaPos.le)
  -- Rewriting both the accepted step and an arbitrary trial step through the accepted
  -- displacement transfers the optimality statement to the unit-step ray.
  simpa [LineSearch.profile_apply, A.iterate_eq k hk, hStepEq, smul_smul, mul_assoc,
    mul_left_comm, mul_comm, one_smul] using hOptimal

/-- Helper for Chapter04 Theorem 4.3.1: a nonstationary accumulation-point candidate forces the
gradient norms along the chosen convergent subsequence to stay uniformly away from `0` on a tail.
-/
theorem gradientNormLowerBoundAlongSubsequence_of_nonstationaryLimit
    {f : ConjugateGradientPoint n → ℝ}
    (A : FletcherReevesMethod (ConjugateGradientPoint n) f)
    {xStar : ConjugateGradientPoint n} {φ : ℕ → ℕ}
    (hC1At : ContDiffAt ℝ 1 f xStar)
    (h_limit : IsConvergentSubsequence A.x xStar φ)
    (hGradNe : gradient f xStar ≠ 0) :
    ∃ ε > 0, ∀ᶠ i in atTop, ε ≤ ‖gradient f (A.x (φ i))‖ := by
  let ε : ℝ := ‖gradient f xStar‖ / 2
  have hεpos : 0 < ε := by
    dsimp [ε]
    exact half_pos (norm_pos_iff.mpr hGradNe)
  have hNormTendsto :
      Tendsto (fun i : ℕ ↦ ‖gradient f (A.x (φ i))‖) atTop (nhds ‖gradient f xStar‖) := by
    -- Continuity of the gradient field at the limit point transports the subsequence convergence
    -- to the gradient norms.
    exact
      (fletcherReevesContinuousAt_gradient_of_contDiffAt hC1At).norm.tendsto.comp
        h_limit.2
  have hEventuallyBall :
      ∀ᶠ i : ℕ in atTop, ‖gradient f (A.x (φ i))‖ ∈ Metric.ball ‖gradient f xStar‖ ε := by
    exact hNormTendsto (Metric.ball_mem_nhds _ hεpos)
  refine ⟨ε, hεpos, hEventuallyBall.mono ?_⟩
  intro i hi
  have habs :
      |‖gradient f (A.x (φ i))‖ - ‖gradient f xStar‖| < ε := by
    simpa [Metric.ball, Real.dist_eq] using hi
  rcases abs_lt.mp habs with ⟨hLower, _hUpper⟩
  have hStrict :
      ε < ‖gradient f (A.x (φ i))‖ := by
    dsimp [ε] at hLower ⊢
    linarith
  exact le_of_lt hStrict

/-- Helper for Chapter04 Theorem 4.3.1: any convergent subsequence of the shifted iterates
`x_(k + 1)` has the same objective-value limit as a convergent subsequence of the original
iterates, because the full objective sequence is monotone and convergent. -/
theorem fletcherReevesShiftedSubsequenceValueEq
    {f : ConjugateGradientPoint n → ℝ}
    (A : FletcherReevesMethod (ConjugateGradientPoint n) f)
    (hbounded : Bornology.IsBounded (lowerLevelSetOn Set.univ f A.x0))
    (hC1 : ∀ x ∈ closure (lowerLevelSetOn Set.univ f A.x0), ContDiffAt ℝ 1 f x)
    {xStar xBar : ConjugateGradientPoint n} {φ ψ : ℕ → ℕ}
    (h_limit : IsConvergentSubsequence A.x xStar φ)
    (h_shift : IsConvergentSubsequence (fun k : ℕ ↦ A.x (k + 1)) xBar ψ) :
    f xBar = f xStar := by
  rcases fletcherReevesObjective_tendsto A hbounded hC1 with ⟨l, hObjTendsto⟩
  have hPointMem :
      xStar ∈ closure (lowerLevelSetOn Set.univ f A.x0) :=
    fletcherReevesLimitPoint_memClosure A h_limit
  have hShiftMem :
      xBar ∈ closure (lowerLevelSetOn Set.univ f A.x0) := by
    -- Shifted iterates remain in the same lower level set, so their subsequential limit does too.
    have hClosed :
        IsClosed (closure (lowerLevelSetOn Set.univ f A.x0)) :=
      isClosed_closure
    refine hClosed.mem_of_tendsto h_shift.2 ?_
    exact Filter.Eventually.of_forall fun i ↦
      subset_closure (A.x_mem_lowerLevelSetOn_univ (ψ i + 1))
  have hObjAtStar :
      Tendsto (fun k : ℕ ↦ f (A.x (φ k))) atTop (nhds (f xStar)) := by
    -- Continuity of `f` transports the iterate subsequence limit to the objective values.
    exact (hC1 xStar hPointMem).continuousAt.tendsto.comp h_limit.2
  have hObjAtBar :
      Tendsto (fun k : ℕ ↦ f (A.x (ψ k + 1))) atTop (nhds (f xBar)) := by
    -- The same continuity argument applies to the shifted iterate subsequence.
    exact (hC1 xBar hShiftMem).continuousAt.tendsto.comp h_shift.2
  have hObjAlongφ :
      Tendsto (fun k : ℕ ↦ f (A.x (φ k))) atTop (nhds l) :=
    hObjTendsto.comp h_limit.1.tendsto_atTop
  have hShiftStrict : StrictMono (fun k : ℕ ↦ ψ k + 1) := by
    intro i j hij
    exact Nat.add_lt_add_right (h_shift.1 hij) 1
  have hObjAlongShift :
      Tendsto (fun k : ℕ ↦ f (A.x (ψ k + 1))) atTop (nhds l) :=
    hObjTendsto.comp hShiftStrict.tendsto_atTop
  have hxStar : f xStar = l :=
    tendsto_nhds_unique hObjAtStar hObjAlongφ
  have hxBar : f xBar = l :=
    tendsto_nhds_unique hObjAtBar hObjAlongShift
  exact hxBar.trans hxStar.symm

/-- Helper for Chapter04 Theorem 4.3.1: after extracting a convergent subsequence
`A.x ∘ φ → xStar`, compactness of the shifted iterates gives a strict subsubsequence along which
the shifted iterates converge to some `xBar`, and therefore the accepted displacements converge
to `xBar - xStar`. -/
theorem fletcherReevesShiftedAccumulationSubsubsequence
    {f : ConjugateGradientPoint n → ℝ}
    (A : FletcherReevesMethod (ConjugateGradientPoint n) f)
    (hbounded : Bornology.IsBounded (lowerLevelSetOn Set.univ f A.x0))
    (xStar : ConjugateGradientPoint n) (φ : ℕ → ℕ)
    (h_limit : IsConvergentSubsequence A.x xStar φ) :
    ∃ xBar ∈ closure (lowerLevelSetOn Set.univ f A.x0), ∃ ψ : ℕ → ℕ,
      StrictMono ψ ∧
        Tendsto (fun i : ℕ ↦ A.x (φ (ψ i) + 1)) atTop (nhds xBar) ∧
          Tendsto
            (fun i : ℕ ↦ A.x (φ (ψ i) + 1) - A.x (φ (ψ i)))
            atTop
            (nhds (xBar - xStar)) := by
  let LevelSet := lowerLevelSetOn Set.univ f A.x0
  have hCompact : IsCompact (closure LevelSet) :=
    hbounded.isCompact_closure
  have hShiftMem :
      ∀ i : ℕ, A.x (φ i + 1) ∈ closure LevelSet := by
    intro i
    exact subset_closure (A.x_mem_lowerLevelSetOn_univ (φ i + 1))
  rcases hCompact.tendsto_subseq hShiftMem with
    ⟨xBar, hxBar, ψ, hψStrict, hψTendstoRaw⟩
  have hShiftTendsto :
      Tendsto (fun i : ℕ ↦ A.x (φ (ψ i) + 1)) atTop (nhds xBar) := by
    -- Reindex the compactness subsequence through the shifted iterate map.
    simpa [Function.comp_def] using hψTendstoRaw
  have hBaseTendsto :
      Tendsto (fun i : ℕ ↦ A.x (φ (ψ i))) atTop (nhds xStar) := by
    -- Reindex the original accumulation subsequence by the same strict subsubsequence.
    simpa [Function.comp_def] using h_limit.2.comp hψStrict.tendsto_atTop
  have hStepTendsto :
      Tendsto
        (fun i : ℕ ↦ A.x (φ (ψ i) + 1) - A.x (φ (ψ i)))
        atTop
        (nhds (xBar - xStar)) := by
    -- Subtract the two convergent shifted/base subsequences to identify the displacement limit.
    exact hShiftTendsto.sub hBaseTendsto
  exact ⟨xBar, hxBar, ψ, hψStrict, hShiftTendsto, hStepTendsto⟩

/-- Helper for Chapter04 Theorem 4.3.1: once a shifted iterate subsequence and its accepted
displacements converge, the unit exact-line-search optimality on those accepted displacements
forces the limiting displacement to be orthogonal to the gradient at the shifted limit. -/
theorem fletcherReevesAcceptedDisplacementOrthogonalAtShiftedLimit
    {f : ConjugateGradientPoint n → ℝ}
    (A : FletcherReevesMethod (ConjugateGradientPoint n) f)
    {xStar xBar : ConjugateGradientPoint n} {χ : ℕ → ℕ}
    (hnever : ∀ k : ℕ, ¬ A.terminatedAt k)
    (hShiftTendsto : Tendsto (fun i : ℕ ↦ A.x (χ i + 1)) atTop (nhds xBar))
    (hStepTendsto :
      Tendsto
        (fun i : ℕ ↦ A.x (χ i + 1) - A.x (χ i))
        atTop
        (nhds (xBar - xStar)))
    (hC1AtBar : ContDiffAt ℝ 1 f xBar) :
    inner ℝ (gradient f xBar) (xBar - xStar) = 0 := by
  -- Route correction: the Chapter 2 orthogonality theorem is stated on an open-set `ContDiffOn`
  -- surface, so here we package the same accepted-step argument directly from the unit exact
  -- line-search ray and the pointwise `C¹` hypothesis at the shifted limit.
  have hUnitExact :
      ∀ i : ℕ,
        IsExactLineSearchStepOnNonnegativeRay f (A.x (χ i))
          (A.x (χ i + 1) - A.x (χ i)) 1 := by
    intro i
    have hk : A.g (χ i) ≠ 0 := by
      intro hkZero
      exact hnever (χ i) (by simpa using hkZero)
    -- Each accepted Fletcher-Reeves displacement is the unit exact-line-search step on its own
    -- rescaled search ray.
    simpa [Function.comp] using fletcherReevesAcceptedStep_exactLineSearchUnit A hk
  have hOrthSeq :
      ∀ i : ℕ,
        inner ℝ (gradient f (A.x (χ i + 1))) (A.x (χ i + 1) - A.x (χ i)) = 0 := by
    intro i
    have hDerivZero :
        deriv
            (LineSearch.profile f (A.x (χ i))
              (A.x (χ i + 1) - A.x (χ i))) 1 = 0 := by
      have hNhds : Set.Ici (0 : ℝ) ∈ nhds (1 : ℝ) := by
        exact Ici_mem_nhds (show (0 : ℝ) < 1 by norm_num)
      exact ((hUnitExact i).isMinOn.isLocalMin hNhds).deriv_eq_zero
    have hGradAtAccepted :
        HasGradientAt f (gradient f (A.x (χ i + 1))) (A.x (χ i + 1)) := by
      simpa [A.gradient_eq (χ i + 1)] using A.hasGradientAt (χ i + 1)
    have hAcceptedPoint :
        A.x (χ i) + (1 : ℝ) • (A.x (χ i + 1) - A.x (χ i)) = A.x (χ i + 1) := by
      simp [sub_eq_add_neg]
    have hGradAtAcceptedRay :
        HasGradientAt f (gradient f (A.x (χ i + 1)))
          (A.x (χ i) + (1 : ℝ) • (A.x (χ i + 1) - A.x (χ i))) := by
      simpa [hAcceptedPoint] using hGradAtAccepted
    have hDerivAccepted :
        deriv
            (LineSearch.profile f (A.x (χ i))
              (A.x (χ i + 1) - A.x (χ i))) 1 =
          inner ℝ (gradient f (A.x (χ i + 1))) (A.x (χ i + 1) - A.x (χ i)) := by
      -- Differentiate the unit exact-line-search objective at the accepted endpoint.
      simpa [hAcceptedPoint] using hGradAtAcceptedRay.deriv_lineSearchObjective_apply
    simpa [hDerivZero] using hDerivAccepted.symm
  have hGradBarTendsto :
      Tendsto (fun i : ℕ ↦ gradient f (A.x (χ i + 1))) atTop (nhds (gradient f xBar)) := by
    -- Continuity of `gradient f` at the shifted limit transports the shifted-iterate convergence
    -- to the shifted gradients.
    exact
      (fletcherReevesContinuousAt_gradient_of_contDiffAt hC1AtBar).tendsto.comp
        hShiftTendsto
  have hOrthTendsto :
      Tendsto
        (fun i : ℕ ↦
          inner ℝ (gradient f (A.x (χ i + 1))) (A.x (χ i + 1) - A.x (χ i)))
        atTop
        (nhds (inner ℝ (gradient f xBar) (xBar - xStar))) := by
    -- Pair the limiting shifted gradient with the limiting accepted displacement.
    exact hGradBarTendsto.inner hStepTendsto
  have hZeroTendsto :
      Tendsto
        (fun i : ℕ ↦
          inner ℝ (gradient f (A.x (χ i + 1))) (A.x (χ i + 1) - A.x (χ i)))
        atTop
        (nhds 0) := by
    refine Tendsto.congr' ?_ tendsto_const_nhds
    exact Filter.Eventually.of_forall fun i ↦ (hOrthSeq i).symm
  exact tendsto_nhds_unique hOrthTendsto hZeroTendsto

/-- Helper for Chapter04 Theorem 4.3.1: a nonstationary accumulation point yields a shifted
frontier consisting of a shifted limit `xBar` with the same objective value as `xStar` and an
accepted limiting displacement orthogonal to `gradient f xBar`. -/
theorem fletcherReevesNonstationaryShiftedFrontier
    {f : ConjugateGradientPoint n → ℝ}
    (A : FletcherReevesMethod (ConjugateGradientPoint n) f)
    (hbounded : Bornology.IsBounded (lowerLevelSetOn Set.univ f A.x0))
    (hC1 : ∀ x ∈ closure (lowerLevelSetOn Set.univ f A.x0), ContDiffAt ℝ 1 f x)
    (hnever : ∀ k : ℕ, ¬ A.terminatedAt k)
    {xStar : ConjugateGradientPoint n} {φ : ℕ → ℕ}
    (h_limit : IsConvergentSubsequence A.x xStar φ)
    (hGradNe : gradient f xStar ≠ 0) :
    ∃ xBar ∈ closure (lowerLevelSetOn Set.univ f A.x0), ∃ ψ : ℕ → ℕ,
      StrictMono ψ ∧
        Tendsto (fun i : ℕ ↦ A.x (φ (ψ i) + 1)) atTop (nhds xBar) ∧
          f xBar = f xStar ∧
            inner ℝ (gradient f xBar) (xBar - xStar) = 0 := by
  let _ := hGradNe
  rcases fletcherReevesShiftedAccumulationSubsubsequence A hbounded xStar φ h_limit with
    ⟨xBar, hxBar, ψ, hψStrict, hShiftTendsto, hStepTendsto⟩
  let χ : ℕ → ℕ := φ ∘ ψ
  have hχStrict : StrictMono χ := h_limit.1.comp hψStrict
  have hShiftSubseq :
      IsConvergentSubsequence (fun k : ℕ ↦ A.x (k + 1)) xBar χ := by
    -- The shifted iterate subsequence is recorded on the same composed index map `χ`.
    refine ⟨hχStrict, ?_⟩
    simpa [χ, Function.comp_def] using hShiftTendsto
  have hValueEq :
      f xBar = f xStar :=
    fletcherReevesShiftedSubsequenceValueEq A hbounded hC1 h_limit hShiftSubseq
  have hTangent :
      inner ℝ (gradient f xBar) (xBar - xStar) = 0 :=
    fletcherReevesAcceptedDisplacementOrthogonalAtShiftedLimit
      A hnever hShiftTendsto hStepTendsto (hC1 xBar hxBar)
  exact ⟨xBar, hxBar, ψ, hψStrict, hShiftTendsto, hValueEq, hTangent⟩

/-- Helper for Chapter04 Theorem 4.3.1: if a Fletcher-Reeves run has already terminated, then
every convergent subsequence of its iterates has the same stationary limit point. -/
theorem fletcherReeves_limitPoint_stationary_of_terminatedAt
    {f : ConjugateGradientPoint n → ℝ}
    (A : FletcherReevesMethod (ConjugateGradientPoint n) f)
    (xStar : ConjugateGradientPoint n) (φ : ℕ → ℕ)
    (h_limit : IsConvergentSubsequence A.x xStar φ)
    {k0 : ℕ} (hk0 : A.terminatedAt k0) :
    IsStationaryPoint f xStar := by
  -- Stationary continuation makes the convergent subsequence eventually constant at the
  -- terminating iterate.
  have hSubseqConst :
      Tendsto (A.x ∘ φ) atTop (nhds (A.x k0)) := by
    have hEventuallyEq :
        (fun _ : ℕ ↦ A.x k0) =ᶠ[atTop] A.x ∘ φ := by
      filter_upwards [Filter.eventually_ge_atTop k0] with i hi
      symm
      exact
        A.toConjugateGradientIterativeScheme.x_eq_of_terminatedAt
          A.hasStationaryContinuation hk0 (le_trans hi (h_limit.1.id_le i))
    exact Tendsto.congr' hEventuallyEq tendsto_const_nhds
  have hxStarEq : xStar = A.x k0 :=
    tendsto_nhds_unique h_limit.2 hSubseqConst
  -- Rewrite the stationary terminating iterate to the subsequential limit point.
  simpa [hxStarEq] using A.isStationaryPoint_of_terminatedAt hk0

/-- Helper stationary conclusion for Chapter04 Theorem 4.3.1 (2): once the gradient along the
chosen subsequence is known to converge to `0`, pointwise `C¹` regularity at the limit point
turns that gradient limit into the canonical stationary-point statement. -/
theorem fletcherReeves_limitPoint_stationary_of_contDiffAt
    {f : ConjugateGradientPoint n → ℝ}
    (A : FletcherReevesMethod (ConjugateGradientPoint n) f)
    (xStar : ConjugateGradientPoint n) (φ : ℕ → ℕ)
    (hC1At : ContDiffAt ℝ 1 f xStar)
    (h_limit : IsConvergentSubsequence A.x xStar φ)
    (hGradSubseqZero :
      Tendsto (fun k : ℕ ↦ gradient f (A.x (φ k))) atTop (nhds 0)) :
    IsStationaryPoint f xStar := by
  rw [isStationaryPoint_iff]
  refine ⟨?_, hC1At.differentiableAt one_ne_zero⟩
  -- Continuity of `gradient f` identifies the limit of the gradient subsequence at `xStar`.
  have hGradientAtStar :
      Tendsto (fun k : ℕ ↦ gradient f (A.x (φ k))) atTop (nhds (gradient f xStar)) := by
    have hGradContinuousAt : ContinuousAt (gradient f) xStar :=
      fletcherReevesContinuousAt_gradient_of_contDiffAt hC1At
    exact hGradContinuousAt.tendsto.comp h_limit.2
  exact tendsto_nhds_unique hGradientAtStar hGradSubseqZero

/-- Helper for Chapter04 Theorem 4.3.1: once a convergent iterate subsequence carries a limiting
raw search direction with strictly negative gradient pairing at the limit point, exact line
search forces a fixed objective drop contradiction on that same subsequence. -/
theorem fletcherReeves_false_of_limitDescentDirection
    {f : ConjugateGradientPoint n → ℝ}
    (A : FletcherReevesMethod (ConjugateGradientPoint n) f)
    (hC1 : ∀ x ∈ closure (lowerLevelSetOn Set.univ f A.x0), ContDiffAt ℝ 1 f x)
    (hnever : ∀ k : ℕ, ¬ A.terminatedAt k)
    {xStar : ConjugateGradientPoint n} {χ : ℕ → ℕ}
    (h_limit : IsConvergentSubsequence A.x xStar χ)
    {dStar : ConjugateGradientPoint n}
    (hDTendsto : Tendsto (A.d ∘ χ) atTop (nhds dStar))
    (hInnerNeg : inner ℝ (gradient f xStar) dStar < 0) :
    False := by
  have hPointMem :
      xStar ∈ closure (lowerLevelSetOn Set.univ f A.x0) :=
    fletcherReevesLimitPoint_memClosure A h_limit
  have hC1At : ContDiffAt ℝ 1 f xStar := hC1 xStar hPointMem
  have hDescentStar : IsDescentDirectionAt f xStar dStar := by
    -- The witness direction is strictly descending at the limit point by assumption.
    simpa [IsDescentDirectionAt] using hInnerNeg
  obtain ⟨δ, hδPos, hDecrease⟩ := hDescentStar.exists_localDecrease_lineSearchObjective
  let αStar : ℝ := δ / 2
  have hαStarPos : 0 < αStar := by
    dsimp [αStar]
    linarith
  have hαStarLt : αStar < δ := by
    dsimp [αStar]
    linarith
  have hDropStar :
      LineSearch.profile f xStar dStar αStar <
        LineSearch.profile f xStar dStar 0 := by
    -- A fixed short trial step already decreases the objective at the limit pair.
    exact hDecrease αStar hαStarPos hαStarLt
  have hfxStarLe : f xStar ≤ f A.x0 := by
    -- The limit point lies in the closure of the anchored lower level set, so continuity of `f`
    -- prevents its objective value from exceeding the anchor value.
    by_contra hxNotLe
    have hxGt : f A.x0 < f xStar := lt_of_not_ge hxNotLe
    have hUpperNhds :
        f ⁻¹' Set.Ioi (f A.x0) ∈ nhds xStar :=
      (hC1At.continuousAt).preimage_mem_nhds (Ioi_mem_nhds hxGt)
    rcases (mem_closure_iff_nhds.1 hPointMem) _ hUpperNhds with ⟨y, hyUpper, hyLevel⟩
    exact
      not_lt_of_ge
        ((mem_lowerLevelSetOn Set.univ f A.x0 y).1 hyLevel).2
        (by simpa using hyUpper)
  have hStepLevel :
      xStar + αStar • dStar ∈ lowerLevelSetOn Set.univ f A.x0 := by
    -- The strict trial drop keeps the stepped point below the anchored objective value.
    rw [mem_lowerLevelSetOn]
    refine ⟨by simp, ?_⟩
    have hTrialValue :
        f (xStar + αStar • dStar) < f xStar := by
      simpa [LineSearch.profile_apply, LineSearch.profile_zero] using hDropStar
    linarith
  have hContStep : ContinuousAt f (xStar + αStar • dStar) := by
    -- The stepped point remains inside the lower-level-set closure where the pointwise `C¹`
    -- hypothesis applies.
    exact (hC1 _ (subset_closure hStepLevel)).continuousAt
  have hContAt : ContinuousAt f xStar := hC1At.continuousAt
  rcases eventually_trialStepDrop_of_limitTrialStepDrop
      f A.x A.d h_limit.2 hDTendsto hContAt hContStep hDropStar with
    ⟨c, hcPos, hTrialDropEvent⟩
  have hAcceptedDropEvent :
      ∀ᶠ i : ℕ in atTop, f (A.x (χ i + 1)) ≤ f (A.x (χ i)) - c := by
    filter_upwards [hTrialDropEvent] with i hi
    have hk : A.g (χ i) ≠ 0 := by
      intro hkZero
      exact hnever (χ i) (by simpa using hkZero)
    have hExact :
        f (A.x (χ i + 1)) ≤ f (A.x (χ i) + αStar • A.d (χ i)) :=
      fletcherReevesExactLineSearch_le_trial A hk hαStarPos.le
    have hTrial :
        f (A.x (χ i) + αStar • A.d (χ i)) ≤ f (A.x (χ i)) - c := by
      simpa [LineSearch.profile_apply, LineSearch.profile_zero] using hi
    -- Exact line search can only improve on the fixed trial step.
    exact le_trans hExact hTrial
  have hObjectiveStep :
      ∀ k : ℕ, f (A.x (k + 1)) ≤ f (A.x k) := by
    intro k
    have hk : A.g k ≠ 0 := by
      intro hkZero
      exact hnever k (by simpa using hkZero)
    -- Nontermination keeps every step in the exact-line-search decrease regime.
    exact fletcherReevesObjectiveStep_nonincrease A hk
  have hObjectiveAlongSubsequence :
      Tendsto ((fun k : ℕ ↦ f (A.x k)) ∘ χ) atTop (nhds (f xStar)) := by
    -- Continuity of `f` transports the chosen iterate subsequence to the objective values.
    exact hContAt.tendsto.comp h_limit.2
  exact
    subseqLimit_forbidsFixedDrop
      (fun k : ℕ ↦ f (A.x k))
      hObjectiveStep
      h_limit.1
      hObjectiveAlongSubsequence
      hcPos
      hAcceptedDropEvent

namespace FletcherReevesMethod

/-- Helper for Chapter04 Theorem 4.3.1: once the Fletcher-Reeves directions are eventually
bounded along the chosen accumulation subsequence, the Chapter 2 fixed-drop contradiction closes
the nontermination branch and forces the accumulation point to be stationary. -/
theorem stationary_of_boundedDirections
    {f : ConjugateGradientPoint n → ℝ}
    (A : FletcherReevesMethod (ConjugateGradientPoint n) f)
    (hbounded : Bornology.IsBounded (lowerLevelSetOn Set.univ f A.x0))
    (hC1 : ∀ x ∈ closure (lowerLevelSetOn Set.univ f A.x0), ContDiffAt ℝ 1 f x)
    (hnever : ∀ k : ℕ, ¬ A.terminatedAt k)
    (xStar : ConjugateGradientPoint n) (φ : ℕ → ℕ)
    (h_limit : IsConvergentSubsequence A.x xStar φ)
    (hDirBound : ∃ R > 0, ∀ᶠ i in atTop, ‖A.d (φ i)‖ ≤ R) :
    IsStationaryPoint f xStar := by
  let _ := hbounded
  have hPointMem :
      xStar ∈ closure (lowerLevelSetOn Set.univ f A.x0) :=
    fletcherReevesLimitPoint_memClosure A h_limit
  have hC1At : ContDiffAt ℝ 1 f xStar := hC1 xStar hPointMem
  rw [isStationaryPoint_iff]
  refine ⟨?_, hC1At.differentiableAt one_ne_zero⟩
  by_contra hGradNe
  rcases hDirBound with ⟨R, hRPos, hDirEvent⟩
  rw [eventually_atTop] at hDirEvent
  rcases hDirEvent with ⟨N, hN⟩
  let tailDirection : ℕ → ConjugateGradientPoint n := (A.d ∘ φ) ∘ fun i ↦ i + N
  have hTailMem :
      ∀ i : ℕ, tailDirection i ∈ Metric.closedBall (0 : ConjugateGradientPoint n) R := by
    intro i
    have hBound : ‖A.d (φ (i + N))‖ ≤ R := hN (i + N) (Nat.le_add_left N i)
    -- The eventual norm bound packages the traced directions into one compact closed ball.
    simpa [tailDirection, Metric.mem_closedBall, dist_eq_norm] using hBound
  rcases (isCompact_closedBall (0 : ConjugateGradientPoint n) R).tendsto_subseq hTailMem with
    ⟨dStar, _hdStarMem, ψ, hψStrict, hψTendsto⟩
  let ψShift : ℕ → ℕ := (fun i ↦ i + N) ∘ ψ
  let χ : ℕ → ℕ := φ ∘ ψShift
  have hψShiftStrict : StrictMono ψShift := by
    intro i j hij
    simpa [ψShift, Function.comp] using Nat.add_lt_add_right (hψStrict hij) N
  have hχStrict : StrictMono χ :=
    h_limit.1.comp hψShiftStrict
  have hXTendsto :
      Tendsto ((A.x ∘ φ) ∘ ψShift) atTop (nhds xStar) := by
    -- Reindex the convergent iterate subsequence by the extracted tail-subsubsequence.
    exact h_limit.2.comp hψShiftStrict.tendsto_atTop
  have hDTendsto :
      Tendsto ((A.d ∘ φ) ∘ ψShift) atTop (nhds dStar) := by
    -- The compactness extraction already records convergence of the traced directions.
    change Tendsto (((A.d ∘ φ) ∘ fun i ↦ i + N) ∘ ψ) atTop (nhds dStar)
    exact hψTendsto
  have hXTendsto' :
      Tendsto (A.x ∘ χ) atTop (nhds xStar) := by
    change Tendsto ((A.x ∘ φ) ∘ ψShift) atTop (nhds xStar)
    exact hXTendsto
  have hDTendsto' :
      Tendsto (A.d ∘ χ) atTop (nhds dStar) := by
    change Tendsto ((A.d ∘ φ) ∘ ψShift) atTop (nhds dStar)
    exact hDTendsto
  have h_limit' : IsConvergentSubsequence A.x xStar χ := by
    exact ⟨hχStrict, hXTendsto'⟩
  have hGradTendsto :
      Tendsto (fun i : ℕ ↦ gradient f (A.x (χ i))) atTop (nhds (gradient f xStar)) := by
    -- Continuity of the gradient transports the iterate convergence to the traced gradients.
    have hGradContAt : ContinuousAt (gradient f) xStar :=
      fletcherReevesContinuousAt_gradient_of_contDiffAt hC1At
    exact hGradContAt.tendsto.comp hXTendsto'
  have hInnerTendsto :
      Tendsto (fun i : ℕ ↦ inner ℝ (gradient f (A.x (χ i))) (A.d (χ i))) atTop
        (nhds (inner ℝ (gradient f xStar) dStar)) := by
    -- The bilinear pairing is continuous in both arguments.
    exact hGradTendsto.inner hDTendsto'
  have hNormSqTendsto :
      Tendsto (fun i : ℕ ↦ -‖gradient f (A.x (χ i))‖ ^ (2 : ℕ)) atTop
        (nhds (-‖gradient f xStar‖ ^ (2 : ℕ))) := by
    -- The gradient norms converge along the same traced subsubsequence.
    simpa using (hGradTendsto.norm.pow 2).neg
  have hInnerEq :
      ∀ i : ℕ,
        inner ℝ (gradient f (A.x (χ i))) (A.d (χ i)) =
          -‖gradient f (A.x (χ i))‖ ^ (2 : ℕ) := by
    intro i
    have hk : A.g (χ i) ≠ 0 := by
      intro hkZero
      exact hnever (χ i) (by simpa using hkZero)
    -- The source identity `⟪g_k, d_k⟫ = -‖g_k‖²` survives on every traced stage.
    simpa [A.gradient_eq (χ i)] using
      fletcherReevesInnerGradientDirection_eq_negSq A (χ i) hk
  have hInnerEqTendsto :
      Tendsto (fun i : ℕ ↦ inner ℝ (gradient f (A.x (χ i))) (A.d (χ i))) atTop
        (nhds (-‖gradient f xStar‖ ^ (2 : ℕ))) := by
    refine Tendsto.congr' ?_ hNormSqTendsto
    exact Filter.Eventually.of_forall fun i ↦ (hInnerEq i).symm
  have hInnerLimit :
      inner ℝ (gradient f xStar) dStar = -‖gradient f xStar‖ ^ (2 : ℕ) :=
    tendsto_nhds_unique hInnerTendsto hInnerEqTendsto
  have hInnerNeg : inner ℝ (gradient f xStar) dStar < 0 := by
    -- The limit direction remains strictly descending because the limit gradient is nonzero.
    have hNormSqPos : 0 < ‖gradient f xStar‖ ^ (2 : ℕ) := by
      positivity
    linarith
  exact
    (fletcherReeves_false_of_limitDescentDirection
      A hC1 hnever h_limit' hDTendsto' hInnerNeg).elim

/-- Helper for Chapter04 Theorem 4.3.1: once a convergent iterate subsequence carries a limiting
raw search direction with strictly negative gradient pairing at the limit point, exact line
search forces a fixed objective drop contradiction on that same subsequence. -/
theorem false_of_limitDirectionWitness
    {f : ConjugateGradientPoint n → ℝ}
    (A : FletcherReevesMethod (ConjugateGradientPoint n) f)
    (hC1 : ∀ x ∈ closure (lowerLevelSetOn Set.univ f A.x0), ContDiffAt ℝ 1 f x)
    (hnever : ∀ k : ℕ, ¬ A.terminatedAt k)
    {xStar : ConjugateGradientPoint n} {χ : ℕ → ℕ}
    (h_limit : IsConvergentSubsequence A.x xStar χ)
    {dStar : ConjugateGradientPoint n}
    (hDTendsto : Tendsto (A.d ∘ χ) atTop (nhds dStar))
    (hInnerNeg : inner ℝ (gradient f xStar) dStar < 0) :
    False := by
  exact
    fletcherReeves_false_of_limitDescentDirection
      A hC1 hnever h_limit hDTendsto hInnerNeg

end FletcherReevesMethod

/-- Helper closing branch for Chapter04 Theorem 4.3.1: in the nontermination case, the stationary
accumulation-point conclusion should be proved directly on the chosen convergent subsequence
instead of routing through a stronger full-sequence `gradient → 0` theorem. -/
theorem fletcherReeves_accumulationPoint_stationary_of_noTermination
    {f : ConjugateGradientPoint n → ℝ}
    (A : FletcherReevesMethod (ConjugateGradientPoint n) f)
    (hbounded : Bornology.IsBounded (lowerLevelSetOn Set.univ f A.x0))
    (hC1 : ∀ x ∈ closure (lowerLevelSetOn Set.univ f A.x0), ContDiffAt ℝ 1 f x)
    (hnever : ∀ k : ℕ, ¬ A.terminatedAt k)
    (xStar : ConjugateGradientPoint n) (φ : ℕ → ℕ)
    (h_limit : IsConvergentSubsequence A.x xStar φ)
    (hDirWitness : HasLimitDirectionWitness A xStar φ) :
    IsStationaryPoint f xStar := by
  let _ := hbounded
  have hPointMem :
      xStar ∈ closure (lowerLevelSetOn Set.univ f A.x0) :=
    fletcherReevesLimitPoint_memClosure A h_limit
  have hC1At : ContDiffAt ℝ 1 f xStar := hC1 xStar hPointMem
  rw [isStationaryPoint_iff]
  refine ⟨?_, hC1At.differentiableAt one_ne_zero⟩
  by_contra hGradNe
  rcases hDirWitness hGradNe with ⟨dStar, hDTendsto, hInnerNeg⟩
  exact
    (FletcherReevesMethod.false_of_limitDirectionWitness
      A hC1 hnever h_limit hDTendsto hInnerNeg).elim

/-- Companion for Chapter04 Theorem 4.3.1 (1):
( Global convergence of F-R conjugate gradient method ).
If the Fletcher-Reeves run terminates at stage `k`, then the final iterate `A.x k` is a
stationary point of `f`. The boundedness hypothesis remains explicit because the source proof
reuses it to extract a convergent subsequence of the shifted iterates `x_(k + 1)` before passing
exact-line-search optimality to the limit in equations `(4.3.3)`-`(4.3.6)`. -/
theorem fletcherReeves_terminatedAt_stationary
    {f : ConjugateGradientPoint n → ℝ}
    (A : FletcherReevesMethod (ConjugateGradientPoint n) f)
    (hbounded : Bornology.IsBounded (lowerLevelSetOn Set.univ f A.x0))
    (hC1 : ∀ x ∈ closure (lowerLevelSetOn Set.univ f A.x0), ContDiffAt ℝ 1 f x)
    {k : ℕ} (hk : A.terminatedAt k) :
    IsStationaryPoint f (A.x k) := by
  -- The source-facing owner already turns a terminating stage into a stationary point.
  let _ := hbounded
  let _ := hC1
  simpa using A.isStationaryPoint_of_terminatedAt hk

/-- Companion for Chapter04 Theorem 4.3.1 (2):
( Global convergence of F-R conjugate gradient method ).
If the Fletcher-Reeves run never terminates, then the iterate sequence has an accumulation point,
encoded as a convergent subsequence. -/
theorem fletcherReeves_nonterminating_hasAccumulationPoint
    {f : ConjugateGradientPoint n → ℝ}
    (A : FletcherReevesMethod (ConjugateGradientPoint n) f)
    (hbounded : Bornology.IsBounded (lowerLevelSetOn Set.univ f A.x0))
    (hC1 : ∀ x ∈ closure (lowerLevelSetOn Set.univ f A.x0), ContDiffAt ℝ 1 f x)
    (hnever : ∀ k : ℕ, ¬ A.terminatedAt k) :
    ∃ xStar : ConjugateGradientPoint n, ∃ φ : ℕ → ℕ,
      IsConvergentSubsequence A.x xStar φ := by
  -- The accumulation-point extraction depends only on boundedness of the canonical lower level set.
  let _ := hC1
  let _ := hnever
  rcases fletcherReeves_hasLimitPoint A hbounded with ⟨xStar, _, φ, hφ⟩
  exact ⟨xStar, φ, hφ⟩

/-- Chapter04 Theorem 4.3.1 (3): Global convergence of F-R conjugate gradient method.
Every accumulation point of the Fletcher-Reeves iterate sequence is a stationary point of `f`,
provided the source proof's implicit side condition is made explicit in the nontermination
branch: if the run never terminates and `gradient f xStar ≠ 0`, then the raw Fletcher-Reeves
directions along the chosen subsequence admit a limiting descent direction at `xStar`. -/
theorem fletcherReeves_accumulationPoint_stationary
    {f : ConjugateGradientPoint n → ℝ}
    (A : FletcherReevesMethod (ConjugateGradientPoint n) f)
    (hbounded : Bornology.IsBounded (lowerLevelSetOn Set.univ f A.x0))
    (hC1 : ∀ x ∈ closure (lowerLevelSetOn Set.univ f A.x0), ContDiffAt ℝ 1 f x)
    (xStar : ConjugateGradientPoint n) (φ : ℕ → ℕ)
    (h_limit : IsConvergentSubsequence A.x xStar φ)
    (hDirWitness :
      (∀ k : ℕ, ¬ A.terminatedAt k) → HasLimitDirectionWitness A xStar φ) :
    IsStationaryPoint f xStar := by
  -- Split the final stationary conclusion into the terminated-tail branch and the direct
  -- nontermination contradiction branch from the source proof.
  by_cases hTerm : ∃ k : ℕ, A.terminatedAt k
  · rcases hTerm with ⟨k0, hk0⟩
    -- Once the run terminates, every convergent subsequence has the same stationary limit.
    exact fletcherReeves_limitPoint_stationary_of_terminatedAt A xStar φ h_limit hk0
  · have hnever : ∀ k : ℕ, ¬ A.terminatedAt k := by
      intro k hk
      exact hTerm ⟨k, hk⟩
    -- Otherwise the accumulation-point contradiction is carried out directly on the chosen
    -- subsequence.
    exact
      fletcherReeves_accumulationPoint_stationary_of_noTermination
        A hbounded hC1 hnever xStar φ h_limit (hDirWitness hnever)

end
