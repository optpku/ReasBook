/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import ReasLib.Analysis.Convex.FiniteCombination
import SunYuanOptimizationTheoryMethods.Chapter14.EuclideanSubgradient
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import ReasLib.Optimization.Algorithms.Subgradient.Conjugate
import ReasLib.Optimization.LineSearch.NormSquared
import Mathlib.Tactic.Recall

noncomputable section

section

variable {n : ℕ}

open Chapter14
open scoped BigOperators

local notation "Point" => Chapter14.Point n


/-- Convex combinations of the stored subgradients from the active set. -/
def activeSubgradientHull (g : ℕ → Point) (I : Finset ℕ) : Set Point :=
  convexHull ℝ (Set.range (fun i : I => g i.val))

theorem mem_activeSubgradientHull_iff {g : ℕ → Point} {I : Finset ℕ} {z : Point} :
    z ∈ activeSubgradientHull g I ↔
      ∃ w : I → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i = 1) ∧ z = ∑ i, w i • g i.val :=
  mem_convexHull_range_iff_exists_barycentric_weights_fintype

/-- Equations (14.5.1)–(14.5.3). Minimizing the norm and minimizing its square
give the same directions. The retained directions need not be orthogonal. -/
def SatisfiesConjugateSubgradientStepTwo (g : ℕ → Point) (I : Finset ℕ) (d : Point) : Prop :=
  -d ∈ activeSubgradientHull g I ∧ ∀ z ∈ activeSubgradientHull g I, ‖d‖ ≤ ‖z‖

theorem satisfiesConjugateSubgradientStepTwo_iff (g : ℕ → Point) (I : Finset ℕ) (d : Point) :
    SatisfiesConjugateSubgradientStepTwo g I d ↔
      (∃ w : I → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i = 1) ∧ -d = ∑ i, w i • g i.val) ∧
      ∀ w : I → ℝ, (∀ i, 0 ≤ w i) → (∑ i, w i = 1) → ‖d‖ ≤ ‖∑ i, w i • g i.val‖ := by
  refine and_congr mem_activeSubgradientHull_iff ?_
  constructor
  · intro hm w hw hsum
    exact hm _ (mem_activeSubgradientHull_iff.mpr ⟨w, hw, hsum, rfl⟩)
  · intro hm z hz
    obtain ⟨w, hw, hsum, rfl⟩ := mem_activeSubgradientHull_iff.mp hz
    exact hm w hw hsum

#check @_root_.SatisfiesSufficientDescentStep

#check @_root_.satisfiesSufficientDescentStep_iff
example (f : Point → ℝ) (x y d : Point) (α m₂ : ℝ) :
    SatisfiesSufficientDescentStep f x y d α m₂ ↔
      f y ≤ f x - m₂ * α * ‖d‖ ^ 2 := by
  apply _root_.satisfiesSufficientDescentStep_iff <;> assumption

/-- `IsConjugateSubgradientTrialStep f x y d α m₂ m₃ ε` records Step 3 of Algorithm 14.5.1:
`y = x + α d`, and either the sufficient-descent inequality `(14.5.4)` holds or the short-step
condition `(14.5.5)` holds. -/
def IsConjugateSubgradientTrialStep
    (f : Point → ℝ) (x y d : Point) (α m₂ m₃ ε : ℝ) : Prop :=
  y = x + α • d ∧
    (SatisfiesSufficientDescentStep f x y d α m₂ ∨ ‖y - x‖ ≤ m₃ * ε)

/-- Unfolding `IsConjugateSubgradientTrialStep f x y d α m₂ m₃ ε` gives the Step-3 update and
the alternative conditions `(14.5.4)` and `(14.5.5)`. -/
theorem isConjugateSubgradientTrialStep_iff
    (f : Point → ℝ) (x y d : Point) (α m₂ m₃ ε : ℝ) :
    IsConjugateSubgradientTrialStep f x y d α m₂ m₃ ε ↔
      y = x + α • d ∧
        (SatisfiesSufficientDescentStep f x y d α m₂ ∨ ‖y - x‖ ≤ m₃ * ε) :=
  Iff.rfl

#check @_root_.SatisfiesConjugateSubgradientAcceptanceTest

#check @_root_.satisfiesConjugateSubgradientAcceptanceTest_iff
example (g d : Point) (m₁ : ℝ) :
    SatisfiesConjugateSubgradientAcceptanceTest g d m₁ ↔
      inner ℝ g d ≥ -(m₁ * ‖d‖ ^ 2) := by
  apply _root_.satisfiesConjugateSubgradientAcceptanceTest_iff <;> assumption

/-- `HasAcceptingBundleSubgradient f y d m₁` means that Step 4 admits some
`g ∈ ∂ f(y)` satisfying the acceptance inequality `(14.5.6)`. -/
def HasAcceptingBundleSubgradient
    (f : Point → ℝ) (y d : Point) (m₁ : ℝ) : Prop :=
  ∃ g : Point,
    IsSubgradientAt f y g ∧ SatisfiesConjugateSubgradientAcceptanceTest g d m₁

/-- Unfolding `HasAcceptingBundleSubgradient f y d m₁` gives the Step-4 existence condition
from `(14.5.6)`. -/
theorem hasAcceptingBundleSubgradient_iff
    (f : Point → ℝ) (y d : Point) (m₁ : ℝ) :
    HasAcceptingBundleSubgradient f y d m₁ ↔
      ∃ g : Point,
        IsSubgradientAt f y g ∧ SatisfiesConjugateSubgradientAcceptanceTest g d m₁ :=
  Iff.rfl

/-- Chapter14 Algorithm 14.5.1: the conjugate subgradient method for `f : ℝ^n → ℝ` starts from
an initial point `x₁`, a stagewise subgradient sequence `g_k` with `g₁ ∈ ∂ f(x₁)`, parameters
`0 < m₂ < m₁ < 1 / 2`, `0 < m₃ < 1`, `ε > 0`, `η > 0`, and the initial active set `I₁ = {1}`.
Step 2 minimizes the norm of an active convex combination. At continuing stages
the recorded trial point satisfies Step 3. Step 4 tests for a subgradient
satisfying (14.5.6) and Step 5 retains the indices near the next iterate. -/
structure MinimumNormConjugateSubgradientMethod (n : ℕ) where
  objective : EuclideanSpace ℝ (Fin n) → ℝ
  initialPoint : EuclideanSpace ℝ (Fin n)
  subgradient : ℕ → EuclideanSpace ℝ (Fin n)
  m₁ : ℝ
  m₂ : ℝ
  m₃ : ℝ
  ε : ℝ
  η : ℝ
  iterate : ℕ → EuclideanSpace ℝ (Fin n)
  trialPoint : ℕ → EuclideanSpace ℝ (Fin n)
  direction : ℕ → EuclideanSpace ℝ (Fin n)
  stepSize : ℕ → ℝ
  activeSet : ℕ → Finset ℕ
  m₂_pos : 0 < m₂
  m₂_lt_m₁ : m₂ < m₁
  m₁_lt_one_half : m₁ < 1 / 2
  m₃_pos : 0 < m₃
  m₃_lt_one : m₃ < 1
  ε_pos : 0 < ε
  η_pos : 0 < η
  iterate_one : iterate 1 = initialPoint
  subgradient_one_mem : IsSubgradientAt objective initialPoint (subgradient 1)
  activeSet_one : activeSet 1 = ({1} : Finset ℕ)
  direction_one : direction 1 = -subgradient 1
  stepTwoSpec : ∀ k, 1 ≤ k →
    SatisfiesConjugateSubgradientStepTwo subgradient (activeSet k) (direction k)
  trialStep :
    ∀ k, 1 ≤ k → η < ‖direction k‖ →
      IsConjugateSubgradientTrialStep
        objective
        (iterate k)
        (trialPoint k)
        (direction k)
        (stepSize k)
        m₂
        m₃
        ε
  trialSubgradient_mem :
    ∀ k, 1 ≤ k → η < ‖direction k‖ →
      IsSubgradientAt objective (trialPoint k) (subgradient (k + 1))
  subgradient_succ_accepts_of_hasAcceptingBundleSubgradient :
    ∀ k, 1 ≤ k → η < ‖direction k‖ →
      HasAcceptingBundleSubgradient objective (trialPoint k) (direction k) m₁ →
        SatisfiesConjugateSubgradientAcceptanceTest (subgradient (k + 1)) (direction k) m₁
  iterate_succ_of_accepting :
    ∀ k, 1 ≤ k → η < ‖direction k‖ →
      HasAcceptingBundleSubgradient objective (trialPoint k) (direction k) m₁ →
        iterate (k + 1) = trialPoint k
  iterate_succ_of_rejecting :
    ∀ k, 1 ≤ k → η < ‖direction k‖ →
      ¬ HasAcceptingBundleSubgradient objective (trialPoint k) (direction k) m₁ →
        iterate (k + 1) = iterate k
  activeSet_succ :
    ∀ k, 1 ≤ k → η < ‖direction k‖ →
      activeSet (k + 1) =
        (insert (k + 1) (activeSet k)).filter
          (fun i ↦ ‖iterate i - iterate (k + 1)‖ ≤ ε)

namespace MinimumNormConjugateSubgradientMethod

/-- A conjugate subgradient method coerces to its objective function `ℝ^n → ℝ`. -/
instance instCoeFun :
    CoeFun (MinimumNormConjugateSubgradientMethod n) (fun _ ↦ Point → ℝ) where
  coe method := method.objective

/-- Evaluating `method` as a function returns its objective value. -/
theorem coe_apply (method : MinimumNormConjugateSubgradientMethod n) (x : Point) :
    method x = method.objective x :=
  rfl

/-- `method.shiftedIterate k` is the iterate sequence reindexed from stage `1`, i.e.
`x_(k + 1)`. -/
def shiftedIterate (method : MinimumNormConjugateSubgradientMethod n) : ℕ → Point :=
  fun k ↦ method.iterate (k + 1)

/-- Unfolding `method.shiftedIterate` gives the source iterate sequence `x_(k + 1)`. -/
theorem shiftedIterate_apply (method : MinimumNormConjugateSubgradientMethod n) (k : ℕ) :
    method.shiftedIterate k = method.iterate (k + 1) :=
  rfl

/-- `method.stopsAt k` is the Step-2 stopping condition `‖d_k‖ ≤ η`. -/
def stopsAt (method : MinimumNormConjugateSubgradientMethod n) (k : ℕ) : Prop :=
  ‖method.direction k‖ ≤ method.η

/-- `method.dropSetAt k` is the Step-5 index set `T_k` of iterates more than `ε` away from
`x_(k + 1)`. -/
def dropSetAt
    (method : MinimumNormConjugateSubgradientMethod n) (k : ℕ) : Finset ℕ :=
  (insert (k + 1) (method.activeSet k)).filter
    (fun i ↦ method.ε < ‖method.iterate i - method.iterate (k + 1)‖)

/-- Unfolding `method.stopsAt k` gives the Step-2 condition `‖d_k‖ ≤ η`. -/
theorem stopsAt_iff
    (method : MinimumNormConjugateSubgradientMethod n) (k : ℕ) :
    stopsAt method k ↔ ‖method.direction k‖ ≤ method.η :=
  Iff.rfl

/-- Unfolding `method.dropSetAt k` gives the Step-5 index condition
`ε < ‖x_i - x_(k + 1)‖`. -/
theorem mem_dropSetAt_iff
    (method : MinimumNormConjugateSubgradientMethod n) (k i : ℕ) :
    i ∈ dropSetAt method k ↔
      i ∈ insert (k + 1) (method.activeSet k) ∧
        method.ε < ‖method.iterate i - method.iterate (k + 1)‖ := by
  simp [dropSetAt]

/-- The initial Step-2 direction is the restart direction `d₁ = -g₁`. -/
theorem direction_one_eq_neg_subgradient
    (method : MinimumNormConjugateSubgradientMethod n) :
    method.direction 1 = -method.subgradient 1 :=
  method.direction_one

/-- Step 2 selects a minimum norm aggregate. -/
theorem stepTwoSpecAt (method : MinimumNormConjugateSubgradientMethod n) {k : ℕ} (hk : 1 ≤ k) :
    SatisfiesConjugateSubgradientStepTwo method.subgradient (method.activeSet k)
      (method.direction k) :=
  method.stepTwoSpec k hk

/-- At the initial point `x₁`, the recorded vector `g₁` is a subgradient of
`method.objective`. -/
theorem subgradient_one_mem_at_initialPoint
    (method : MinimumNormConjugateSubgradientMethod n) :
    IsSubgradientAt method.objective method.initialPoint (method.subgradient 1) :=
  method.subgradient_one_mem

/-- If `η < ‖d_k‖`, the recorded Step-3 trial point is `x_k + α_k d_k`. -/
theorem trialPoint_eq_add_smul_direction
    (method : MinimumNormConjugateSubgradientMethod n) {k : ℕ}
    (hk : 1 ≤ k) (hcontinue : method.η < ‖method.direction k‖) :
    method.trialPoint k = method.iterate k + method.stepSize k • method.direction k :=
  ((isConjugateSubgradientTrialStep_iff
      method.objective
      (method.iterate k)
      (method.trialPoint k)
      (method.direction k)
      (method.stepSize k)
      method.m₂
      method.m₃
      method.ε).1 (method.trialStep k hk hcontinue)).1

/-- If `η < ‖d_k‖`, the recorded vector `g_(k + 1)` is a subgradient of `method.objective` at
the trial point `y_k`. -/
theorem subgradient_succ_mem_at_trialPoint
    (method : MinimumNormConjugateSubgradientMethod n) {k : ℕ}
    (hk : 1 ≤ k) (hcontinue : method.η < ‖method.direction k‖) :
    IsSubgradientAt method.objective (method.trialPoint k) (method.subgradient (k + 1)) :=
  method.trialSubgradient_mem k hk hcontinue

/-- If `η < ‖d_k‖` and Step 4 is in the accepting case, the recorded vector `g_(k + 1)`
itself satisfies the acceptance inequality `(14.5.6)`. -/
theorem subgradient_succ_accepts_at_trialPoint_of_hasAcceptingBundleSubgradient
    (method : MinimumNormConjugateSubgradientMethod n) {k : ℕ}
    (hk : 1 ≤ k) (hcontinue : method.η < ‖method.direction k‖)
    (haccept :
      HasAcceptingBundleSubgradient
        method.objective
        (method.trialPoint k)
        (method.direction k)
        method.m₁) :
    SatisfiesConjugateSubgradientAcceptanceTest
      (method.subgradient (k + 1))
      (method.direction k)
      method.m₁ :=
  method.subgradient_succ_accepts_of_hasAcceptingBundleSubgradient k hk hcontinue haccept

/-- If `η < ‖d_k‖`, then Step 4 either accepts `y_k` because some subgradient at `y_k`
satisfies `(14.5.6)` or keeps `x_(k + 1) = x_k` when no such subgradient exists. -/
theorem iterate_succ_eq_trialPoint_or_self
    (method : MinimumNormConjugateSubgradientMethod n) {k : ℕ}
    (hk : 1 ≤ k) (hcontinue : method.η < ‖method.direction k‖) :
    (HasAcceptingBundleSubgradient
        method.objective
        (method.trialPoint k)
        (method.direction k)
        method.m₁ ∧
      method.iterate (k + 1) = method.trialPoint k) ∨
    (¬ HasAcceptingBundleSubgradient
        method.objective
        (method.trialPoint k)
        (method.direction k)
        method.m₁ ∧
      method.iterate (k + 1) = method.iterate k) := by
  by_cases haccept :
      HasAcceptingBundleSubgradient
        method.objective
        (method.trialPoint k)
        (method.direction k)
        method.m₁
  · exact Or.inl ⟨haccept, method.iterate_succ_of_accepting k hk hcontinue haccept⟩
  · exact Or.inr ⟨haccept, method.iterate_succ_of_rejecting k hk hcontinue haccept⟩

end MinimumNormConjugateSubgradientMethod

end
