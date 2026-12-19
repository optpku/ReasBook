/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter14.Theorem_14_5_4

/-! # A nonterminating bundle run with uniformly short tail steps

At model budget one, every cut with the opposite first-coordinate sign
is excluded. The newest cut defines the direction. Step sizes tend to zero,
but direction norms stay strictly above the stopping tolerance. -/

noncomputable section

namespace BundleChecks

open Chapter14

def lastWeight : (k : ℕ) → Fin k → ℝ
  | 0 => Fin.elim0
  | k+1 => fun i => if i = Fin.last k then 1 else 0

lemma last_combination {n : ℕ} (g : ℕ → Point n) (k : ℕ) :
    bundleLinearCombination g (lastWeight (k+1)) = g (k+1) := by
  simp [bundleLinearCombination, lastWeight, ite_smul]

lemma last_feasible (t : (k : ℕ) → Fin k → ℝ) (k : ℕ) {b : ℝ}
    (h : t (k+1) (Fin.last k) ≤ b) :
    BundleWeightFeasible t b (k+1) (lastWeight (k+1)) := by
  refine ⟨by simp [lastWeight], ?_, ?_⟩
  · intro i
    by_cases h : i = Fin.last k <;> simp [lastWeight, h]
  · simpa [lastWeight, ite_mul] using h
namespace Alternating

abbrev E := EuclideanSpace ℝ (Fin 2)
def vec (a b : ℝ) : E := WithLp.toLp 2 ![a,b]
@[simp] lemma vec_fst (a b : ℝ) : vec a b 0 = a := rfl
@[simp] lemma vec_snd (a b : ℝ) : vec a b 1 = b := rfl

lemma prod (a b : ℝ) (y : E) : inner ℝ (vec a b) y = a * y 0 + b * y 1 := by
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two, mul_comm]

def f (x : E) := |x 0| + |x 1| / 4
lemma convex : ConvexOn ℝ Set.univ f := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ a b ha hb _
  simp only [f, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  have aux (i : Fin 2) : |a * x i + b * y i| ≤ a * |x i| + b * |y i| := by
    apply (abs_add_le ..).trans
    rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
  linarith [aux 0, aux 1]

lemma bound {x g : E} (hg : IsSubgradientAt f x g) : ‖g‖ ≤ 2 := by
  have h := (isSubgradientAt_iff _ _ _).mp hg (x + g)
  rw [add_sub_cancel_left, real_inner_self_eq_norm_sq] at h
  have hn := real_inner_self_eq_norm_sq g
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two] at hn
  simp only [star_trivial] at hn
  have h₀ : |g 0| ≤ ‖g‖ := by nlinarith [norm_nonneg g, sq_abs (g 0), sq_nonneg (g 1)]
  have h₁ : |g 1| ≤ ‖g‖ := by nlinarith [norm_nonneg g, sq_abs (g 1), sq_nonneg (g 0)]
  simp only [f, PiLp.add_apply] at h
  nlinarith [abs_add_le (x 0) (g 0), abs_add_le (x 1) (g 1)]

def r (k : ℕ) := (1/2 : ℝ)^k
def s (k : ℕ) := (-1 : ℝ)^k
def x (k : ℕ) := vec (s k * r k) (8 + 3 * r k / 4)
def g (k : ℕ) := vec (s k) (1/4)
def err (k : ℕ) (i : Fin k) := 1 + f (x k) - inner ℝ (g (i.val+1)) (x k)
def step (k : ℕ) := 3 * r k / 2

lemma rp (k : ℕ) : 0 < r k := by unfold r; positivity
lemma ss (k : ℕ) : s k * s k = 1 := by simp [s, ← mul_pow]
lemma alt (k : ℕ) : s (k+1) = -s k := by simp [s, pow_succ]
lemma halve (k : ℕ) : r (k+1) = r k / 2 := by simp [r, pow_succ, div_eq_mul_inv]
lemma val (k : ℕ) : f (x k) = 2 + 19 * r k / 16 := by
  have h : |s k| = 1 := by simp [s]
  simp only [f, x, vec_fst, vec_snd, abs_mul, h, abs_of_pos (rp k),
    abs_of_pos (show 0 < 8 + 3 * r k / 4 by linarith [rp k])]
  ring

lemma eq_val (k : ℕ) : inner ℝ (g k) (x k) = f (x k) := by
  rw [val, g, prod, x, vec_fst, vec_snd, ← mul_assoc, ss]
  ring

lemma subgrad (k : ℕ) : IsSubgradientAt f (x k) (g k) := by
  rw [isSubgradientAt_iff]
  intro y
  rw [inner_sub_right, eq_val, g, prod]
  have h := le_abs_self (s k * y 0)
  rw [abs_mul, show |s k| = 1 by simp [s], one_mul] at h
  change f (x k) + _ ≤ |y 0| + |y 1| / 4
  linarith [le_abs_self (y 1)]

lemma norm_sq (k : ℕ) : ‖g k‖^2 = 17/16 := by
  rw [← real_inner_self_eq_norm_sq, g, prod, vec_fst, vec_snd, ss]
  norm_num

lemma move (k : ℕ) : x (k+1) = x k + step k • (-g k) := by
  ext i
  fin_cases i <;> simp [x, g, step, alt, halve] <;> ring

lemma desc (k : ℕ) :
    SatisfiesSufficientDescentStep f (x k) (x (k+1)) (-g k) (step k) (1/8) := by
  rw [SatisfiesSufficientDescentStep, val, val, norm_neg, norm_sq, halve, step]
  linarith [rp k]

lemma newest (k : ℕ) : err (k+1) (Fin.last k) = 1 := by
  simp [err, eq_val]

/-- The budget at 1 forces the weighted average to have the current sign. -/
lemma min_norm (k : ℕ) (μ : Fin k → ℝ) (hm : BundleWeightFeasible err 1 k μ) :
    ‖g k‖ ≤ ‖bundleLinearCombination g μ‖ := by
  have hi (i : Fin k) :
      r k * inner ℝ (g (i.val + 1)) (g k) + err k i = r k * (17/16) + 1 := by
    rw [err, val, g, g, prod, prod, x, vec_fst, vec_snd, vec_fst, vec_snd]
    ring
  have hsum : r k * inner ℝ (bundleLinearCombination g μ) (g k) +
      (∑ i, μ i * err k i) = r k * (17/16) + 1 := by
    rw [bundleLinearCombination, sum_inner, Finset.mul_sum, ← Finset.sum_add_distrib]
    calc
      _ = ∑ i, μ i * (r k * (17/16) + 1) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [real_inner_smul_left, ← hi i]
        ring
      _ = _ := by rw [← Finset.sum_mul, hm.1, one_mul]
  have he : 17/16 ≤ inner ℝ (bundleLinearCombination g μ) (g k) := by
    apply le_of_mul_le_mul_left _ (rp k)
    linarith [hm.2.2]
  have hp : 0 < ‖g k‖ := by nlinarith [norm_sq k, norm_nonneg (g k)]
  apply le_of_mul_le_mul_right _ hp
  rw [← sq, norm_sq]
  exact he.trans (real_inner_le_norm _ _)

lemma more (k : ℕ) : 1 / 2 < ‖-g k‖ := by
  rw [norm_neg]
  nlinarith [norm_sq k, norm_nonneg (g k)]

def run : TwoToleranceBundleMethod 2 where
  objective := f
  initialPoint := x 1
  iterate := x
  subgradient := g
  trialPoint := fun k => x (k+1)
  trialStepSize := step
  bundleWeight := lastWeight
  direction := fun k => -g k
  linearizationError := err
  m1 := 1/4
  m2 := 1/8
  epsilon := 1
  budget := 1
  eta := 1/2
  m2_pos := by norm_num
  m2_lt_m1 := by norm_num
  m1_lt_half := by norm_num
  epsilon_pos := by norm_num
  budget_pos := by norm_num
  eta_pos := by norm_num
  iterate_one := rfl
  subgradient_one_mem := subgrad 1
  linearizationError_one := newest 0
  stepTwoSpec k hk := by
    cases k with
    | zero => omega
    | succ j =>
      refine ⟨last_feasible _ _ (newest j).le, ?_, ?_⟩
      · rw [last_combination]
        exact min_norm _
      · rw [bundleDirectionFromWeights, last_combination]
  trialStepSpec k _ _ := ⟨move k, Or.inl (desc k)⟩
  trialSubgradientSpec k _ _ := subgrad (k+1)
  iterate_succ_of_serious _ _ _ _ := rfl
  linearizationError_succ_of_serious_old k _ _ _ i := by
    simp only [err, Fin.val_castSucc]
    rw [move, inner_add_right, real_inner_smul_right]
    ring
  linearizationError_succ_of_serious_new k _ _ _ := newest k
  iterate_succ_of_null k _ _ h := (h (desc k)).elim
  linearizationError_succ_of_null_old k _ _ h := (h (desc k)).elim
  linearizationError_succ_of_null_new k _ _ h := (h (desc k)).elim
  iterate_tail_eq_of_stop k _ h := ((not_le.mpr (more k)) h).elim

lemma control : run.SearchControl := by
  apply TwoToleranceBundleMethod.searchControl_of_le_budget le_rfl
  · intro k _ _
    change 0 ≤ step k
    rw [step]
    linarith [rp k]
  · intro k _ _ _
    change inner ℝ (g (k+1)) (-g k) ≥ -(1/4 * ‖-g k‖^2)
    rw [norm_neg, norm_sq, inner_neg_right, g, g, prod, vec_fst, vec_snd, alt, neg_mul, ss]
    norm_num

lemma pos (y : E) : 0 ≤ f y := by unfold f; positivity


end Alternating

namespace Original

variable {n : ℕ}

structure BundleMethod (n : ℕ) where
  objective : Point n → ℝ
  initialPoint : Point n
  iterate : ℕ → Point n
  subgradient : ℕ → Point n
  trialPoint : ℕ → Point n
  trialStepSize : ℕ → ℝ
  bundleWeight : (k : ℕ) → Fin k → ℝ
  direction : ℕ → Point n
  linearizationError : (k : ℕ) → Fin k → ℝ
  m1 : ℝ
  m2 : ℝ
  epsilon : ℝ
  eta : ℝ
  m2_pos : 0 < m2
  m2_lt_m1 : m2 < m1
  m1_lt_half : m1 < (1 / 2 : ℝ)
  epsilon_pos : 0 < epsilon
  eta_pos : 0 < eta
  iterate_one : iterate 1 = initialPoint
  subgradient_one_mem : IsSubgradientAt objective initialPoint (subgradient 1)
  linearizationError_one : linearizationError 1 (0 : Fin 1) = 1
  stepTwoSpec (k : ℕ) (hk : 1 ≤ k) :
    SolvesBundleStepTwoSystem
      subgradient
      linearizationError
      epsilon
      k
      (bundleWeight k)
      (direction k)
  trialStepSpec (k : ℕ) (hk : 1 ≤ k) (hcont : eta < ‖direction k‖) :
    IsBundleTrialStep
      objective
      (iterate k)
      (trialPoint k)
      (subgradient (k + 1))
      (direction k)
      (trialStepSize k)
      m2
      epsilon
  trialSubgradientSpec (k : ℕ) (hk : 1 ≤ k) (hcont : eta < ‖direction k‖) :
    IsAcceptingBundleSubgradient
      objective
      (trialPoint k)
      (subgradient (k + 1))
      (direction k)
      m1
  iterate_succ_of_serious
      (k : ℕ)
      (hk : 1 ≤ k)
      (hcont : eta < ‖direction k‖)
      (hserious :
        SatisfiesSufficientDescentStep
          objective
          (iterate k)
          (trialPoint k)
          (direction k)
          (trialStepSize k)
          m2) :
    iterate (k + 1) = trialPoint k
  linearizationError_succ_of_serious_old
      (k : ℕ)
      (hk : 1 ≤ k)
      (hcont : eta < ‖direction k‖)
      (hserious :
        SatisfiesSufficientDescentStep
          objective
          (iterate k)
          (trialPoint k)
          (direction k)
          (trialStepSize k)
          m2)
      (i : Fin k) :
    linearizationError (k + 1) (Fin.castSucc i) =
      linearizationError k i +
        objective (iterate (k + 1)) -
          objective (iterate k) -
            trialStepSize k * inner ℝ (subgradient (i.1 + 1)) (direction k)
  linearizationError_succ_of_serious_new
      (k : ℕ)
      (hk : 1 ≤ k)
      (hcont : eta < ‖direction k‖)
      (hserious :
        SatisfiesSufficientDescentStep
          objective
          (iterate k)
          (trialPoint k)
          (direction k)
          (trialStepSize k)
          m2) :
    linearizationError (k + 1) (Fin.last k) = 1
  iterate_succ_of_null
      (k : ℕ)
      (hk : 1 ≤ k)
      (hcont : eta < ‖direction k‖)
      (hnull :
        ¬ SatisfiesSufficientDescentStep
            objective
            (iterate k)
            (trialPoint k)
            (direction k)
            (trialStepSize k)
            m2) :
    iterate (k + 1) = iterate k
  linearizationError_succ_of_null_old
      (k : ℕ)
      (hk : 1 ≤ k)
      (hcont : eta < ‖direction k‖)
      (hnull :
        ¬ SatisfiesSufficientDescentStep
            objective
            (iterate k)
            (trialPoint k)
            (direction k)
            (trialStepSize k)
            m2)
      (i : Fin k) :
    linearizationError (k + 1) (Fin.castSucc i) = linearizationError k i
  linearizationError_succ_of_null_new
      (k : ℕ)
      (hk : 1 ≤ k)
      (hcont : eta < ‖direction k‖)
      (hnull :
        ¬ SatisfiesSufficientDescentStep
            objective
            (iterate k)
            (trialPoint k)
            (direction k)
            (trialStepSize k)
            m2) :
    linearizationError (k + 1) (Fin.last k) =
      objective (iterate k) -
        objective (trialPoint k) +
          trialStepSize k * inner ℝ (subgradient (k + 1)) (direction k)
  iterate_tail_eq_of_stop (k : ℕ) (hk : 1 ≤ k) (hstop : ‖direction k‖ ≤ eta)
      (l : ℕ) (hkl : k ≤ l) :
    iterate (l + 1) = iterate k

namespace BundleMethod

def shiftedIterate (method : BundleMethod n) : ℕ → Point n :=
  fun k ↦ method.iterate (k + 1)

def stopsAt (method : BundleMethod n) (k : ℕ) : Prop :=
  ‖method.direction k‖ ≤ method.eta

structure Theorem1454Run (n : ℕ) (C : ℝ) extends BundleMethod n where
  trialStepSize_nonneg :
    ∀ ⦃k : ℕ⦄,
      1 ≤ k →
      eta < ‖direction k‖ →
        0 ≤ trialStepSize k
  subgradientBound_mul_eta_eq_epsilon :
    C * eta = epsilon
  objective_le_optimalValue_add_epsilon_of_stop :
    ∀ ⦃k : ℕ⦄,
      1 ≤ k →
      ‖direction k‖ ≤ eta →
        objective (iterate k) ≤ f⋆[objective] + epsilon

def bundleCutBasePoint
    (C : ℝ)
    (method : Theorem1454Run n C) :
    ℕ → Chapter14.Point n
  | 0 => method.initialPoint
  | j + 1 => method.trialPoint (j + 1)

def bundleCutGapAt
    (C : ℝ)
    (method : Theorem1454Run n C) :
    (k : ℕ) → Fin k → ℝ :=
  fun k i ↦
    method.objective (method.iterate k) -
      method.objective (bundleCutBasePoint C method i.1) +
        inner ℝ (method.subgradient (i.1 + 1))
          (bundleCutBasePoint C method i.1 - method.iterate k)

def bundleThetaValueAt
    (C : ℝ)
    (method : Theorem1454Run n C)
    {k : ℕ}
    (_ : 1 ≤ k)
    (θ : ℝ) : ℝ :=
  method.objective (method.iterate k) -
    (∑ i : Fin k, method.bundleWeight k i * bundleCutGapAt C method k i) -
      θ * ‖method.direction k‖ ^ 2

open Alternating

/-- The unit-budget run also satisfies the old single-parameter definitions. -/
def old : Theorem1454Run 2 2 where
  objective := run.objective
  initialPoint := run.initialPoint
  iterate := run.iterate
  subgradient := run.subgradient
  trialPoint := run.trialPoint
  trialStepSize := run.trialStepSize
  bundleWeight := run.bundleWeight
  direction := run.direction
  linearizationError := run.linearizationError
  m1 := run.m1
  m2 := run.m2
  epsilon := run.epsilon
  eta := run.eta
  m2_pos := run.m2_pos
  m2_lt_m1 := run.m2_lt_m1
  m1_lt_half := run.m1_lt_half
  epsilon_pos := run.epsilon_pos
  eta_pos := run.eta_pos
  iterate_one := run.iterate_one
  subgradient_one_mem := run.subgradient_one_mem
  linearizationError_one := run.linearizationError_one
  stepTwoSpec := run.stepTwoSpec
  trialStepSpec := run.trialStepSpec
  trialSubgradientSpec k hk hc :=
    ⟨run.trialSubgradientSpec k hk hc, control.all_curvature hk (not_le.mpr hc)⟩
  iterate_succ_of_serious := run.iterate_succ_of_serious
  linearizationError_succ_of_serious_old := run.linearizationError_succ_of_serious_old
  linearizationError_succ_of_serious_new := run.linearizationError_succ_of_serious_new
  iterate_succ_of_null := run.iterate_succ_of_null
  linearizationError_succ_of_null_old := run.linearizationError_succ_of_null_old
  linearizationError_succ_of_null_new := run.linearizationError_succ_of_null_new
  iterate_tail_eq_of_stop := run.iterate_tail_eq_of_stop
  trialStepSize_nonneg := fun {k} hk hc => Alternating.control.nonneg k hk (not_le.mpr hc)
  subgradientBound_mul_eta_eq_epsilon := by norm_num [run]
  objective_le_optimalValue_add_epsilon_of_stop := fun {k} _ hs =>
    ((more k).not_ge hs).elim

lemma short {k : ℕ} (hk : 3 ≤ k) :
    ‖old.trialPoint k - old.iterate k‖ ≤ old.eta := by
  change ‖x (k+1) - x k‖ ≤ (1:ℝ)/2
  rw [move, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, norm_neg]
  have hr : r k ≤ 1 / 8 := by
    have := pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num) hk
    norm_num [r] at this ⊢
    exact this
  have hs : step k ≤ 3/16 := by unfold step; linarith
  have hh : 0 ≤ step k := by unfold step; linarith [rp k]
  rw [abs_of_nonneg hh]
  have hu : ‖g k‖ ≤ 2 := by nlinarith [norm_sq k]
  nlinarith

/-- The entire former midpoint implication, specialized to dimension two. -/
def Midpoint : Prop :=
  ∀ (C : ℝ)
    (method : Theorem1454Run 2 C)
    {U : Set (Chapter14.Point 2)}
    (_h_term :
      Chapter14.HasOpenSublevelTerminationHypotheses
        method.objective
        method.initialPoint
        method.shiftedIterate
        C
        U)
    (_hnostop : ∀ j : ℕ, 1 ≤ j → ¬ method.stopsAt j)
    (start : ℕ)
    (hstart_one : 1 ≤ start)
    (_hseriousShortTail :
      ∀ k ≥ start,
        SatisfiesSufficientDescentStep
          method.objective
          (method.iterate k)
          (method.trialPoint k)
          (method.direction k)
          (method.trialStepSize k)
          method.m2 →
          ‖method.trialPoint k - method.iterate k‖ ≤ method.eta)
    (_hnull_tail_from_start :
      ∀ k ≥ start,
        method.eta < ‖method.trialPoint k - method.iterate k‖ →
        ¬ SatisfiesSufficientDescentStep
          method.objective
          (method.iterate k)
          (method.trialPoint k)
          (method.direction k)
          (method.trialStepSize k)
          method.m2),
    ((∃ N : ℕ,
        start ≤ N ∧
          ∀ j ≥ N,
            ‖method.trialPoint j - method.iterate j‖ ≤ method.eta) → False) ∧
      (∀ {k : ℕ} (hkStart : start ≤ k),
        ‖method.trialPoint k - method.iterate k‖ ≤ method.eta →
          bundleThetaValueAt
              C
              method
              (Nat.succ_le_succ (Nat.zero_le k))
              (1 / 2 : ℝ) ≤
            bundleThetaValueAt
              C
              method
              (le_trans hstart_one hkStart)
              (1 / 2 : ℝ)) ∧
      (∀ {k : ℕ} (hkStart : start ≤ k),
        method.eta < ‖method.trialPoint k - method.iterate k‖ →
          bundleThetaValueAt
              C
              method
              (Nat.succ_le_succ (Nat.zero_le k))
              (1 / 2 : ℝ) ≤
            bundleThetaValueAt
              C
              method
              (le_trans hstart_one hkStart)
              (1 / 2 : ℝ) -
            (((1 - 2 * method.m1) / 4 : ℝ) * method.eta ^ 2))

theorem not_midpointTailShellPieces_onFinalTail_of_noStop : ¬ Midpoint := by
  intro h
  have hh : HasOpenSublevelTerminationHypotheses old.objective old.initialPoint
      old.shiftedIterate 2 Set.univ := by
    refine ⟨convex, isOpen_univ, Set.subset_univ _, fun _ _ _ hg => bound hg, 0, ?_⟩
    rintro _ ⟨k, rfl⟩
    exact pos (x (k+1))
  have hn : ∀ j, 1 ≤ j → ¬old.stopsAt j := fun j _ => (more j).not_ge
  have ht := h 2 old hh hn 3 (by decide) (fun _ hk _ => short hk)
    (fun _ hk hl => (hl.not_ge (short hk)).elim)
  exact ht.1 ⟨3, le_rfl, fun _ hk => short hk⟩

end BundleMethod
end Original
end BundleChecks
