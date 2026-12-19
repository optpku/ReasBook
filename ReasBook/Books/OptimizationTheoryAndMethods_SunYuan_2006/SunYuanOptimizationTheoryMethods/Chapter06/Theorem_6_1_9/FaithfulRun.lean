/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter06.Algorithm_6_1_1
import SunYuanOptimizationTheoryMethods.Chapter06.Assumption_6_1_extra_2
import SunYuanOptimizationTheoryMethods.Chapter06.Lemma_6_1_7.Stage

noncomputable section

variable {n : ℕ}

namespace TrustRegionAlgorithm

/-- A source-faithful infinite-run reading of Algorithm `6.1.1`: it keeps the Chapter 6
`TrustRegionAlgorithm` data owner and records the no-restart execution semantics used by
Chapter06 Theorem `6.1.9` as post-termination gradient stuttering. -/
structure FaithfulRun (n : ℕ) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    extends TrustRegionAlgorithm n f where
  gradient_stutter (k : ℕ) :
    toTrustRegionAlgorithm.terminatedAt k →
      toTrustRegionAlgorithm.g (k + 1) = toTrustRegionAlgorithm.g k

/-- An exact-stopping faithful run for Chapter06 Theorem `6.1.9`: it keeps the same
no-restart/stuttering semantics as `FaithfulRun` and additionally packages the textbook exact
stopping rule `ε = 0` into the owner instead of exposing it in the theorem header. -/
structure ExactFaithfulRun (n : ℕ) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    extends FaithfulRun n f where
  epsilon_eq_zero : toFaithfulRun.toTrustRegionAlgorithm.ε = 0

attribute [simp] ExactFaithfulRun.epsilon_eq_zero

/-- Package a post-termination-stuttering `TrustRegionAlgorithm` as the faithful-run owner used
by Chapter06 Theorem `6.1.9`. -/
def toFaithfulRun
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (A : TrustRegionAlgorithm n f)
    (hStutter : ∀ k : ℕ, A.terminatedAt k → A.g (k + 1) = A.g k) :
    FaithfulRun n f where
  toTrustRegionAlgorithm := A
  gradient_stutter := hStutter

/-- Package an exact-stop/post-termination-stuttering `TrustRegionAlgorithm` as the faithful
exact-run owner used by Chapter06 Theorem `6.1.9`. -/
def toExactFaithfulRun
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (A : TrustRegionAlgorithm n f)
    (hε : A.ε = 0)
    (hStutter : ∀ k : ℕ, A.terminatedAt k → A.g (k + 1) = A.g k) :
    ExactFaithfulRun n f where
  toFaithfulRun := A.toFaithfulRun hStutter
  epsilon_eq_zero := hε

/-- `TrustRegionAssumptionA0` transfers across `toFaithfulRun` because the bridge keeps the same
initial point, trust-region subproblems, and trial steps. -/
instance toFaithfulRun_trustRegionAssumptionA0
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (A : TrustRegionAlgorithm n f)
    [TrustRegionAssumptionA0 f A.x0 A.subproblem A.s]
    (hStutter : ∀ k : ℕ, A.terminatedAt k → A.g (k + 1) = A.g k) :
    TrustRegionAssumptionA0 f (A.toFaithfulRun hStutter).x0
      (A.toFaithfulRun hStutter).subproblem (A.toFaithfulRun hStutter).s := by
  simpa [toFaithfulRun] using
    (inferInstance : TrustRegionAssumptionA0 f A.x0 A.subproblem A.s)

/-- `TrustRegionAssumptionA0` transfers across `toExactFaithfulRun` because the bridge keeps the
same initial point, trust-region subproblems, and trial steps. -/
instance toExactFaithfulRun_trustRegionAssumptionA0
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (A : TrustRegionAlgorithm n f)
    [TrustRegionAssumptionA0 f A.x0 A.subproblem A.s]
    (hε : A.ε = 0)
    (hStutter : ∀ k : ℕ, A.terminatedAt k → A.g (k + 1) = A.g k) :
    TrustRegionAssumptionA0 f (A.toExactFaithfulRun hε hStutter).x0
      (A.toExactFaithfulRun hε hStutter).subproblem (A.toExactFaithfulRun hε hStutter).s := by
  simpa [toExactFaithfulRun, toFaithfulRun] using
    (inferInstance : TrustRegionAssumptionA0 f A.x0 A.subproblem A.s)

/-- `TrustRegionAssumptionA0` transfers to the faithful-run owner because it keeps the same
initial point, trust-region subproblems, and trial steps. -/
instance faithfulRun_trustRegionAssumptionA0
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (A : FaithfulRun n f)
    [TrustRegionAssumptionA0 f A.toTrustRegionAlgorithm.x0
      A.toTrustRegionAlgorithm.subproblem A.toTrustRegionAlgorithm.s] :
    TrustRegionAssumptionA0 f A.x0 A.subproblem A.s := by
  let hA0 :
      TrustRegionAssumptionA0 f A.toTrustRegionAlgorithm.x0
        A.toTrustRegionAlgorithm.subproblem A.toTrustRegionAlgorithm.s := inferInstance
  simpa using hA0

/-- `TrustRegionAssumptionA0` transfers to the exact-faithful-run owner because it keeps the same
initial point, trust-region subproblems, and trial steps. -/
instance exactFaithfulRun_trustRegionAssumptionA0
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (A : ExactFaithfulRun n f)
    [TrustRegionAssumptionA0 f A.toTrustRegionAlgorithm.x0
      A.toTrustRegionAlgorithm.subproblem A.toTrustRegionAlgorithm.s] :
    TrustRegionAssumptionA0 f A.x0 A.subproblem A.s := by
  let hA0 :
      TrustRegionAssumptionA0 f A.toTrustRegionAlgorithm.x0
        A.toTrustRegionAlgorithm.subproblem A.toTrustRegionAlgorithm.s := inferInstance
  simpa using hA0

namespace FaithfulRun

/-- If a faithful run has already terminated, post-termination gradient stuttering keeps every
later stage terminated as well. -/
private theorem terminatedAt_of_terminatedAt_le
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (A : FaithfulRun n f)
    {j k : ℕ} (hj : A.terminatedAt j) (hjk : j ≤ k) :
    A.terminatedAt k := by
  rcases Nat.exists_eq_add_of_le hjk with ⟨m, rfl⟩
  induction m with
  | zero =>
      simpa using hj
  | succ m ihm =>
      -- Use the induction hypothesis to show the previous stage is terminated, then stutter once.
      have hPrev : A.terminatedAt (j + m) := ihm (Nat.le_add_right _ _)
      have hStutter : A.g (j + m + 1) = A.g (j + m) :=
        A.gradient_stutter (j + m) hPrev
      -- Route correction: termination depends only on the gradient norm, so rewrite along the
      -- stutter identity instead of reasoning about activity directly.
      rw [TrustRegionAlgorithm.terminatedAt, TrustRegionAlgorithm.gradientNormAt_eq, ← Nat.add_assoc, hStutter]
      exact hPrev

/-- On a faithful run, any active index is already a genuine textbook stage: if some earlier
iteration had terminated, post-termination gradient stuttering would force termination to persist
and contradict later activity. -/
theorem textbookStageAt_of_activeAt
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (A : FaithfulRun n f)
    {k : ℕ} (hk : A.activeAt k) :
    A.textbookStageAt k := by
  intro j hjk
  -- A non-active earlier stage would already be terminated, and faithful stuttering would carry
  -- that termination forward to stage `k`, contradicting the assumed activity at `k`.
  by_contra hjActive
  have hjTerm : A.terminatedAt j := by
    exact not_lt.mp hjActive
  have hkTerm : A.terminatedAt k :=
    A.terminatedAt_of_terminatedAt_le hjTerm hjk
  exact (not_lt_of_ge hkTerm) hk

end FaithfulRun

end TrustRegionAlgorithm
