/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter09.Theorem_9_4_4

noncomputable section

section Chapter09Lemma943

variable {n me mi : ℕ}

namespace QuadraticProgram

/-- The source condition `(9.4.30)` for an active-set run: once the stage `k₀` is reached,
the objective values plateau, `Q(x_{k+1}) = Q(x_k)` for all `k ≥ k₀`. -/
def ActiveSetMethod.satisfies9430
    {P : QuadraticProgram n me mi} {x1 : EuclideanSpace ℝ (Fin n)}
    (A : ActiveSetMethod.Run P x1) (k₀ : ℕ) : Prop :=
  ∀ ⦃k : ℕ⦄, k₀ ≤ k → P.objective (A.x (k + 1)) = P.objective (A.x k)

/-- Unfolding `ActiveSetMethod.satisfies9430` gives the source objective-plateau condition used
for `(9.4.30)`. -/
theorem ActiveSetMethod.satisfies9430_iff
    {P : QuadraticProgram n me mi} {x1 : EuclideanSpace ℝ (Fin n)}
    (A : ActiveSetMethod.Run P x1) (k₀ : ℕ) :
    ActiveSetMethod.satisfies9430 A k₀ ↔
      ∀ ⦃k : ℕ⦄, k₀ ≤ k → P.objective (A.x (k + 1)) = P.objective (A.x k) := by
  -- This theorem is just the definitional expansion of `(9.4.30)`.
  rfl

/-- The source condition `(9.4.35)` at the endpoint indices `k₁ < k₂`: the endpoint stages are
genuine active stages of the run and the working-set subproblem directions vanish there,
`d_{k₁} = 0` and `d_{k₂} = 0`. The run owner records algorithm continuation separately through
`active`, so source-faithful endpoint stages must be stated in that owner rather than on the
weaker bare `ActiveSetMethod` surface. -/
def ActiveSetMethod.satisfies9435
    {P : QuadraticProgram n me mi} {x1 : EuclideanSpace ℝ (Fin n)}
    (A : ActiveSetMethod.Run P x1) (k₁ k₂ : ℕ) : Prop :=
  A.active k₁ ∧ A.direction k₁ = 0 ∧ A.active k₂ ∧ A.direction k₂ = 0

/-- Unfolding `ActiveSetMethod.satisfies9435` gives the run-level `(9.4.35)` package:
the endpoint active stages together with the endpoint zero directions. -/
theorem ActiveSetMethod.satisfies9435_iff
    {P : QuadraticProgram n me mi} {x1 : EuclideanSpace ℝ (Fin n)}
    (A : ActiveSetMethod.Run P x1) (k₁ k₂ : ℕ) :
    ActiveSetMethod.satisfies9435 A k₁ k₂ ↔
      A.active k₁ ∧ A.direction k₁ = 0 ∧ A.active k₂ ∧ A.direction k₂ = 0 := by
  -- This theorem is just the definitional expansion of `(9.4.35)`.
  rfl

/-- The source intermediate-stage condition used in Lemma 9.4.3, expressed on the existing run
owner: for every `k` with `k₁ < k < k₂`, the search direction is nonzero. The later blocking /
no-return consequences used in the source proof are recovered from the Chapter 9.4.4 API rather
than encoded here as a separate zero-step hypothesis, since this run owner only exposes genuine
Step-3 stages through positive step sizes. -/
def ActiveSetMethod.satisfies9436
    {P : QuadraticProgram n me mi} {x1 : EuclideanSpace ℝ (Fin n)}
    (A : ActiveSetMethod.Run P x1) (k₁ k₂ : ℕ) : Prop :=
  ∀ ⦃k : ℕ⦄, k₁ < k → k < k₂ → A.direction k ≠ 0

/-- Unfolding `ActiveSetMethod.satisfies9436` gives the run-level intermediate-stage package:
`d_k ≠ 0` for all `k₁ < k < k₂`. -/
theorem ActiveSetMethod.satisfies9436_iff
    {P : QuadraticProgram n me mi} {x1 : EuclideanSpace ℝ (Fin n)}
    (A : ActiveSetMethod.Run P x1) (k₁ k₂ : ℕ) :
    ActiveSetMethod.satisfies9436 A k₁ k₂ ↔
      ∀ ⦃k : ℕ⦄, k₁ < k → k < k₂ → A.direction k ≠ 0 := by
  -- This theorem is just the definitional expansion of `(9.4.36)`.
  rfl

/-- Any intermediate stage in the source condition `(9.4.36)` has nonzero direction. -/
theorem ActiveSetMethod.direction_ne_zero_of_satisfies9436
    {P : QuadraticProgram n me mi} {x1 : EuclideanSpace ℝ (Fin n)}
    (A : ActiveSetMethod.Run P x1) {k₁ k₂ k : ℕ}
    (h9436 : ActiveSetMethod.satisfies9436 A k₁ k₂)
    (hk₁k : k₁ < k) (hkk₂ : k < k₂) :
    A.direction k ≠ 0 := by
  -- The intermediate-direction hypothesis can be applied directly at the chosen index.
  exact h9436 hk₁k hkk₂

/-- In the repo's `0`-based run indexing, `ActiveSetMethod.sourceWorkingSet A k` is the
Lean-stage bridge `E ∪ A.workingSet k`, where `E` is the fixed equality index set represented by
`Fin me`. Since `A.workingSet 0 = I(x₁)`, this corresponds to the textbook working set
`𝒮_{k+1}` rather than literal `𝒮_k`. -/
def ActiveSetMethod.sourceWorkingSet
    {P : QuadraticProgram n me mi} {x1 : EuclideanSpace ℝ (Fin n)}
    (A : ActiveSetMethod.Run P x1) (k : ℕ) : Finset (Sum (Fin me) (Fin mi)) :=
  Finset.univ.image Sum.inl ∪ (A.workingSet k).image Sum.inr

/-- Unfolding `ActiveSetMethod.sourceWorkingSet` makes the repo's Lean-stage bridge explicit:
it is `E ∪` the stored inequality working set, corresponding to textbook `𝒮_{k+1}`. -/
theorem ActiveSetMethod.sourceWorkingSet_def
    {P : QuadraticProgram n me mi} {x1 : EuclideanSpace ℝ (Fin n)}
    (A : ActiveSetMethod.Run P x1) (k : ℕ) :
    ActiveSetMethod.sourceWorkingSet A k =
      Finset.univ.image Sum.inl ∪ (A.workingSet k).image Sum.inr := by
  -- This is the defining equation of the Lean-stage source working-set bridge.
  rfl

/-- These Lean-stage bridged working sets differ exactly when their inequality parts differ,
because the equality part `E` is fixed across all stages. -/
theorem ActiveSetMethod.sourceWorkingSet_ne_iff
    {P : QuadraticProgram n me mi} {x1 : EuclideanSpace ℝ (Fin n)}
    (A : ActiveSetMethod.Run P x1) {k₁ k₂ : ℕ} :
    ActiveSetMethod.sourceWorkingSet A k₂ ≠ ActiveSetMethod.sourceWorkingSet A k₁ ↔
      A.workingSet k₂ ≠ A.workingSet k₁ := by
  constructor
  · intro hsource hworking
    -- Equality of the stored inequality parts lifts immediately to the bridged source sets.
    apply hsource
    simp [ActiveSetMethod.sourceWorkingSet_def, hworking]
  · intro hworking hsource
    apply hworking
    ext i
    constructor
    · intro hi
      -- Membership of `Sum.inr i` reads off the inequality part of the bridged source set.
      have hmem : Sum.inr i ∈ ActiveSetMethod.sourceWorkingSet A k₂ := by
        simp [ActiveSetMethod.sourceWorkingSet_def, hi]
      rw [hsource] at hmem
      simpa [ActiveSetMethod.sourceWorkingSet_def] using hmem
    · intro hi
      -- The same `Sum.inr` membership argument works in the reverse direction.
      have hmem : Sum.inr i ∈ ActiveSetMethod.sourceWorkingSet A k₁ := by
        simp [ActiveSetMethod.sourceWorkingSet_def, hi]
      rw [← hsource] at hmem
      simpa [ActiveSetMethod.sourceWorkingSet_def] using hmem

/-- The literal textbook working-set notation `𝒮_k`, obtained from the repo's `0`-based run
indexing by shifting one stage: for every `k`, the successor-stage identity
`textbookWorkingSet A (k + 1) = sourceWorkingSet A k` recovers the book's `𝒮_{k+1}` surface. -/
def ActiveSetMethod.textbookWorkingSet
    {P : QuadraticProgram n me mi} {x1 : EuclideanSpace ℝ (Fin n)}
    (A : ActiveSetMethod.Run P x1) (k : ℕ) : Finset (Sum (Fin me) (Fin mi)) :=
  ActiveSetMethod.sourceWorkingSet A k.pred

/-- The textbook-indexed and Lean-stage working-set bridges agree on successor indices. -/
theorem ActiveSetMethod.textbookWorkingSet_succ
    {P : QuadraticProgram n me mi} {x1 : EuclideanSpace ℝ (Fin n)}
    (A : ActiveSetMethod.Run P x1) (k : ℕ) :
    ActiveSetMethod.textbookWorkingSet A (k + 1) = ActiveSetMethod.sourceWorkingSet A k := by
  -- Successor textbook indices match the repo's `0`-based run indexing by `Nat.pred`.
  simp [ActiveSetMethod.textbookWorkingSet]

/-- The source condition `(9.4.37)` is the gap condition `k₂ > k₁ + 1`. -/
def ActiveSetMethod.satisfies9437
    {P : QuadraticProgram n me mi} {x1 : EuclideanSpace ℝ (Fin n)}
    (A : ActiveSetMethod.Run P x1) (k₁ k₂ : ℕ) : Prop :=
  let _ := A
  k₁ + 1 < k₂

/-- Unfolding `ActiveSetMethod.satisfies9437` gives the source gap condition
`k₂ > k₁ + 1` from `(9.4.37)`. -/
theorem ActiveSetMethod.satisfies9437_iff
    {P : QuadraticProgram n me mi} {x1 : EuclideanSpace ℝ (Fin n)}
    (A : ActiveSetMethod.Run P x1) (k₁ k₂ : ℕ) :
    ActiveSetMethod.satisfies9437 A k₁ k₂ ↔
      k₁ + 1 < k₂ := by
  -- This theorem is just the definitional expansion of `(9.4.37)`.
  rfl

/-- Helper for Chapter09 Lemma 9.4.3: activity propagates backward from a later active stage to
every earlier index. -/
theorem ActiveSetMethod.Run.active_of_active_of_le
    {P : QuadraticProgram n me mi} {x1 : EuclideanSpace ℝ (Fin n)}
    (A : ActiveSetMethod.Run P x1) {i j : ℕ}
    (hij : i ≤ j) (hj : A.active j) :
    A.active i := by
  induction hij with
  | refl =>
      -- The endpoint case is immediate.
      simpa using hj
  | @step j hij ih =>
      -- Peel off one active successor step and continue backward.
      exact ih ((A.active_succ_iff j).1 hj).1

/-- Under the source hypotheses of Lemma 9.4.3, the run-level `(9.4.35)` package keeps `k₁`
inside the genuine algorithm execution, so the zero-direction stage at Lean stage `k₁` uses the
Step-2 drop branch recorded by
`A.workingSet (k₁ + 1) = (A.workingSet k₁).erase (A.leavingIndex k₁)`. This is proof-oriented
helper API, not the literal source condition `(9.4.35)`. -/
theorem ActiveSetMethod.workingSet_succ_eq_erase_of_satisfies9435
    {P : QuadraticProgram n me mi} {x1 : EuclideanSpace ℝ (Fin n)}
    (A : ActiveSetMethod.Run P x1) {k₀ k₁ k₂ : ℕ}
    (hk₀₁ : k₀ < k₁)
    (hk₁₂ : k₁ < k₂)
    (h9430 : ActiveSetMethod.satisfies9430 A k₀)
    (h9435 : ActiveSetMethod.satisfies9435 A k₁ k₂)
    (h9436 : ActiveSetMethod.satisfies9436 A k₁ k₂)
    (h9437 : ActiveSetMethod.satisfies9437 A k₁ k₂) :
    A.workingSet (k₁ + 1) = (A.workingSet k₁).erase (A.leavingIndex k₁) := by
  rcases h9435 with ⟨hk₁Active, hk₁Zero, hk₂Active, _⟩
  let _ := hk₀₁
  let _ := hk₁₂
  let _ := h9430
  have hk₁NextDirNeZero : A.direction (k₁ + 1) ≠ 0 :=
    h9436 (show k₁ < k₁ + 1 by omega) h9437
  let _ := hk₁NextDirNeZero
  have hk₁NextActive : A.active (k₁ + 1) :=
    A.active_of_active_of_le (show k₁ + 1 ≤ k₂ by exact Nat.le_of_lt h9437) hk₂Active
  have hk₁NotUnbounded :
      ¬ ActiveSetMethod.UnboundedStage P (A.x k₁) (A.workingSet k₁) :=
    ((A.active_succ_iff k₁).1 hk₁NextActive).2.2
  have hk₁NotTerm : ¬ A.terminatedAt k₁ := by
    intro hterm
    exact (((A.active_succ_iff k₁).1 hk₁NextActive).2.1) ⟨hterm.2.1, hterm.2.2⟩
  have hk₁StageSolved :
      ActiveSetMethod.SolvedStage
        P
        (A.x k₁)
        (A.workingSet k₁)
        (A.workingSet (k₁ + 1))
        (A.direction k₁)
        (A.x (k₁ + 1))
        (A.stepSize k₁)
        (A.eqMultiplier k₁)
        (A.ineqMultiplier k₁)
        (A.enteringIndex k₁)
        (A.leavingIndex k₁) := by
    -- The successor activity rules out the unbounded branch at stage `k₁`.
    rcases A.stage k₁ hk₁Active with hstage | hunbounded
    · exact hstage
    · exact False.elim (hk₁NotUnbounded hunbounded)
  rcases hk₁StageSolved with
    ⟨_, _, _, _, hzeroBranch, _, _, _, _⟩
  -- The zero-direction stage cannot terminate because the run is still active at `k₁ + 1`.
  rcases hzeroBranch hk₁Zero with hterm | hdrop
  · exact False.elim (hk₁NotTerm ⟨hk₁Active, hk₁Zero, hterm⟩)
  · exact hdrop.workingSet_eq

/-- Helper for Chapter09 Lemma 9.4.3: the source zero-endpoint and nonzero-interior hypotheses
force a strict objective drop, contradicting the plateau condition `(9.4.30)`. -/
theorem false_of_objectivePlateau_of_zeroEnds_of_nonzeroBetween
    {P : QuadraticProgram n me mi} {x1 : EuclideanSpace ℝ (Fin n)}
    (A : ActiveSetMethod.Run P x1) {k₀ k₁ k₂ : ℕ}
    (hG : P.G.PosSemidef)
    (hlin :
      ∀ k : ℕ,
        A.active k →
        LinearIndepOn ℝ
          (fun i : Fin (me + mi) ↦
            gradient (P.toConstrainedOptimizationProblem.euclideanConstraint i) (A.x k))
          (P.toConstrainedOptimizationProblem.activeConstraintIndexSet
            (EuclideanSpace.equiv (Fin n) ℝ (A.x k))))
    (hk₀₁ : k₀ < k₁)
    (hk₁₂ : k₁ < k₂)
    (h9430 : ActiveSetMethod.satisfies9430 A k₀)
    (h9435 : ActiveSetMethod.satisfies9435 A k₁ k₂)
    (h9436 : ActiveSetMethod.satisfies9436 A k₁ k₂)
    (h9437 : ActiveSetMethod.satisfies9437 A k₁ k₂) :
    False := by
  rcases h9435 with ⟨hk₁Active, hk₁Zero, hk₂Active, _⟩
  have hk₁NextDirNeZero : A.direction (k₁ + 1) ≠ 0 :=
    h9436 (show k₁ < k₁ + 1 by omega) h9437
  have hk₁NextActive : A.active (k₁ + 1) :=
    A.active_of_active_of_le (show k₁ + 1 ≤ k₂ by omega) hk₂Active
  have hk₁TwoActive : A.active (k₁ + 2) := by
    have hk₁Gap : k₁ + 2 ≤ k₂ := by
      exact Nat.succ_le_of_lt h9437
    exact A.active_of_active_of_le hk₁Gap hk₂Active
  have hk₁NotUnbounded :
      ¬ ActiveSetMethod.UnboundedStage P (A.x k₁) (A.workingSet k₁) :=
    ((A.active_succ_iff k₁).1 hk₁NextActive).2.2
  have hk₁NotTerm : ¬ A.terminatedAt k₁ := by
    intro hterm
    exact (((A.active_succ_iff k₁).1 hk₁NextActive).2.1) ⟨hterm.2.1, hterm.2.2⟩
  have hk₁StageSolved :
      ActiveSetMethod.SolvedStage
        P
        (A.x k₁)
        (A.workingSet k₁)
        (A.workingSet (k₁ + 1))
        (A.direction k₁)
        (A.x (k₁ + 1))
        (A.stepSize k₁)
        (A.eqMultiplier k₁)
        (A.ineqMultiplier k₁)
        (A.enteringIndex k₁)
        (A.leavingIndex k₁) := by
    -- The successor activity rules out the unbounded branch at stage `k₁`.
    rcases A.stage k₁ hk₁Active with hstage | hunbounded
    · exact hstage
    · exact False.elim (hk₁NotUnbounded hunbounded)
  have hk₁Drop :
      ZeroDirectionDropState
        (A.workingSet k₁)
        (A.workingSet (k₁ + 1))
        (A.x k₁)
        (A.x (k₁ + 1))
        (A.ineqMultiplier k₁)
        (A.leavingIndex k₁) := by
    rcases hk₁StageSolved with
      ⟨_, _, _, _, hzeroBranch, _, _, _, _⟩
    -- The zero-direction stage must take the Step-2 drop branch, not terminate.
    rcases hzeroBranch hk₁Zero with hterm | hdrop
    · exact False.elim (hk₁NotTerm ⟨hk₁Active, hk₁Zero, hterm⟩)
    · exact hdrop
  have hk₁NextNotUnbounded :
      ¬ ActiveSetMethod.UnboundedStage P (A.x (k₁ + 1)) (A.workingSet (k₁ + 1)) :=
    ((A.active_succ_iff (k₁ + 1)).1 hk₁TwoActive).2.2
  have hk₁NextStageSolved :
      ActiveSetMethod.SolvedStage
        P
        (A.x (k₁ + 1))
        (A.workingSet (k₁ + 1))
        (A.workingSet (k₁ + 2))
        (A.direction (k₁ + 1))
        (A.x (k₁ + 2))
        (A.stepSize (k₁ + 1))
        (A.eqMultiplier (k₁ + 1))
        (A.ineqMultiplier (k₁ + 1))
        (A.enteringIndex (k₁ + 1))
        (A.leavingIndex (k₁ + 1)) := by
    -- The later active stage again rules out unboundedness at the predecessor stage.
    rcases A.stage (k₁ + 1) hk₁NextActive with hstage | hunbounded
    · exact hstage
    · exact False.elim (hk₁NextNotUnbounded hunbounded)
  obtain ⟨d, hd, hnegativeCandidate⟩ :=
    existsNegativeWorkingSetSubproblemDirection_of_zeroDirectionDrop
      P
      A
      hG
      hk₁Active
      hk₁StageSolved
      hk₁Zero
      hk₁Drop
      (hlin k₁ hk₁Active)
  have hnegativeNext :
      P.workingSetSubproblemObjective (A.x (k₁ + 1)) (A.direction (k₁ + 1)) < 0 := by
    -- Compare the chosen Step-3 direction against the negative feasible candidate.
    have hsolveNext :
        P.solvesWorkingSetSubproblem
          (A.x (k₁ + 1))
          (A.workingSet (k₁ + 1))
          (A.direction (k₁ + 1)) := hk₁NextStageSolved.2.1
    have hmin :=
      (isMinOn_iff.mp <|
        (P.solvesWorkingSetSubproblem_iff
          (A.x (k₁ + 1))
          (A.workingSet (k₁ + 1))
          (A.direction (k₁ + 1))).1 hsolveNext) d hd
    exact lt_of_le_of_lt hmin hnegativeCandidate
  have hstrictNext :
      P.objective (A.x (k₁ + 2)) < P.objective (A.x (k₁ + 1)) :=
    objective_strictDecrease_of_activeSolvedStage_of_negativeSubproblem
      P A hG hk₁NextStageSolved hnegativeNext
  have hstrict :
      P.objective (A.x (k₁ + 2)) < P.objective (A.x k₁) := by
    -- The Step-2 drop keeps the iterate fixed, so the strict drop is measured from `x k₁`.
    simpa [hk₁Drop.iterate_eq] using hstrictNext
  have hplateau₁ : P.objective (A.x (k₁ + 1)) = P.objective (A.x k₁) :=
    h9430 (show k₀ ≤ k₁ by omega)
  have hplateau₂ : P.objective (A.x (k₁ + 2)) = P.objective (A.x (k₁ + 1)) :=
    h9430 (show k₀ ≤ k₁ + 1 by omega)
  have hplateau :
      P.objective (A.x (k₁ + 2)) = P.objective (A.x k₁) := by
    -- The plateau hypothesis makes the two-step objective values coincide.
    calc
      P.objective (A.x (k₁ + 2)) = P.objective (A.x (k₁ + 1)) := hplateau₂
      _ = P.objective (A.x k₁) := hplateau₁
  exact (ne_of_lt hstrict) hplateau

/-- Chapter09 Lemma 9.4.3

Chapter09 Lemma 9.4.3 on the literal textbook working sets `𝒮_k`. Because the run owner stores
`workingSet 0 = 𝒮₁`, the numbered source indices are translated to the repo's `0`-based run
indices only for positive textbook stages; the hypothesis `0 < k₀` keeps the theorem on that
literal source regime, so `k.pred = k - 1` for `k ∈ {k₀, k₁, k₂}`. The source proof also uses
the convexity and active-constraint linear-independence context carried by Theorem 9.4.4, where
the blocking witness `(9.4.40)`-`(9.4.42)` is recovered through the existing strict-drop /
no-return machinery rather than as a separate source-facing hypothesis. -/
theorem ActiveSetMethod.textbookWorkingSet_ne_of_objectivePlateau_of_zeroEnds_of_nonzeroBetween
    {P : QuadraticProgram n me mi} {x1 : EuclideanSpace ℝ (Fin n)}
    (A : ActiveSetMethod.Run P x1) {k₀ k₁ k₂ : ℕ}
    (hG : P.G.PosSemidef)
    (hlin :
      ∀ k : ℕ,
        A.active k →
        LinearIndepOn ℝ
          (fun i : Fin (me + mi) ↦
            gradient (P.toConstrainedOptimizationProblem.euclideanConstraint i) (A.x k))
          (P.toConstrainedOptimizationProblem.activeConstraintIndexSet
            (EuclideanSpace.equiv (Fin n) ℝ (A.x k))))
    (hk₀pos : 0 < k₀)
    (hk₀₁ : k₀ < k₁)
    (hk₁₂ : k₁ < k₂)
    (h9430 : ActiveSetMethod.satisfies9430 A k₀.pred)
    (h9435 : ActiveSetMethod.satisfies9435 A k₁.pred k₂.pred)
    (h9436 : ActiveSetMethod.satisfies9436 A k₁.pred k₂.pred)
    (h9437 : ActiveSetMethod.satisfies9437 A k₁.pred k₂.pred) :
    ActiveSetMethod.textbookWorkingSet A k₂ ≠ ActiveSetMethod.textbookWorkingSet A k₁ := by
  -- Route correction: the imported Theorem 9.4.4 API gives a strict-drop contradiction, so the
  -- textbook working-set inequality follows vacuously from the impossible source window.
  have hk₁pos : 0 < k₁ := lt_trans hk₀pos hk₀₁
  exact False.elim <|
    false_of_objectivePlateau_of_zeroEnds_of_nonzeroBetween
      A
      hG
      hlin
      (Nat.pred_lt_pred hk₀pos.ne' hk₀₁)
      (Nat.pred_lt_pred hk₁pos.ne' hk₁₂)
      h9430
      h9435
      h9436
      h9437

/-- The same Lemma 9.4.3 conclusion on the repo's `0`-based Lean-stage bridge: when the run
indices `k₀ < k₁ < k₂` satisfy the numbered source conditions, the bridged working sets
corresponding to textbook `𝒮_{k₁+1}` and `𝒮_{k₂+1}` differ. This bridge preserves exactly the
source hypotheses from `(9.4.30)` and `(9.4.35)`-`(9.4.37)` inside the same convexity and
active-constraint linear-independence context used by Theorem 9.4.4. -/
theorem ActiveSetMethod.sourceWorkingSet_ne_of_objectivePlateau_of_zeroEnds_of_nonzeroBetween
    {P : QuadraticProgram n me mi} {x1 : EuclideanSpace ℝ (Fin n)}
    (A : ActiveSetMethod.Run P x1) {k₀ k₁ k₂ : ℕ}
    (hG : P.G.PosSemidef)
    (hlin :
      ∀ k : ℕ,
        A.active k →
        LinearIndepOn ℝ
          (fun i : Fin (me + mi) ↦
            gradient (P.toConstrainedOptimizationProblem.euclideanConstraint i) (A.x k))
          (P.toConstrainedOptimizationProblem.activeConstraintIndexSet
            (EuclideanSpace.equiv (Fin n) ℝ (A.x k))))
    (hk₀₁ : k₀ < k₁)
    (hk₁₂ : k₁ < k₂)
    (h9430 : ActiveSetMethod.satisfies9430 A k₀)
    (h9435 : ActiveSetMethod.satisfies9435 A k₁ k₂)
    (h9436 : ActiveSetMethod.satisfies9436 A k₁ k₂)
    (h9437 : ActiveSetMethod.satisfies9437 A k₁ k₂) :
    ActiveSetMethod.sourceWorkingSet A k₂ ≠ ActiveSetMethod.sourceWorkingSet A k₁ := by
  -- The same strict-drop contradiction rules out this source-index configuration outright.
  exact False.elim <|
    false_of_objectivePlateau_of_zeroEnds_of_nonzeroBetween
      A hG hlin hk₀₁ hk₁₂ h9430 h9435 h9436 h9437

/-- The bridged working-set conclusion from Lemma 9.4.3 implies that the stored inequality
working sets at Lean stages `k₁` and `k₂` also differ under the same source conditions
`(9.4.30)`, `(9.4.35)`, `(9.4.36)`, and `(9.4.37)` in the same convexity and
active-constraint linear-independence context used by Theorem 9.4.4. -/
theorem ActiveSetMethod.workingSet_ne_of_objectivePlateau_of_zeroEnds_of_nonzeroBetween
    {P : QuadraticProgram n me mi} {x1 : EuclideanSpace ℝ (Fin n)}
    (A : ActiveSetMethod.Run P x1) {k₀ k₁ k₂ : ℕ}
    (hG : P.G.PosSemidef)
    (hlin :
      ∀ k : ℕ,
        A.active k →
        LinearIndepOn ℝ
          (fun i : Fin (me + mi) ↦
            gradient (P.toConstrainedOptimizationProblem.euclideanConstraint i) (A.x k))
          (P.toConstrainedOptimizationProblem.activeConstraintIndexSet
            (EuclideanSpace.equiv (Fin n) ℝ (A.x k))))
    (hk₀₁ : k₀ < k₁)
    (hk₁₂ : k₁ < k₂)
    (h9430 : ActiveSetMethod.satisfies9430 A k₀)
    (h9435 : ActiveSetMethod.satisfies9435 A k₁ k₂)
    (h9436 : ActiveSetMethod.satisfies9436 A k₁ k₂)
    (h9437 : ActiveSetMethod.satisfies9437 A k₁ k₂) :
    A.workingSet k₂ ≠ A.workingSet k₁ := by
  -- Once the bridged source working sets differ, their stored inequality parts differ as well.
  exact
    (ActiveSetMethod.sourceWorkingSet_ne_iff A).1 <|
      ActiveSetMethod.sourceWorkingSet_ne_of_objectivePlateau_of_zeroEnds_of_nonzeroBetween
        A hG hlin hk₀₁ hk₁₂ h9430 h9435 h9436 h9437

end QuadraticProgram

end Chapter09Lemma943
