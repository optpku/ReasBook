/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter01.Definition_1_4_7
import SunYuanOptimizationTheoryMethods.Chapter02.Definition_2_1_extra_1
import SunYuanOptimizationTheoryMethods.Chapter02.Definition_2_5_extra_4
import SunYuanOptimizationTheoryMethods.Chapter02.Definition_2_5_extra_5
import SunYuanOptimizationTheoryMethods.Chapter02.InitialSublevelSet
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Order.Monotone.Basic
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Sequences
import Mathlib.Topology.UniformSpace.Basic

open Filter
open scoped Gradient

section NonmonotoneArmijo

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

-- Source/core/bridge triage:
-- * source-facing: the window/reference-value data and the exponent-indexed nonmonotone
--   Armijo acceptance test from Theorem 2.5.9;
-- * core/canonical: `IsBacktrackingLineSearchStep` for the geometric trial sequence
--   `h ↦ σ ^ h` along the scaled search direction `τ • d k`;
-- * bridge/view: the exponent view `nonmonotoneArmijoAcceptsAtExponent`, obtained by
--   evaluating the canonical backtracking owner on that geometric trial sequence.

/-- The backtracking steplength `τ σ^h` used at exponent `h`. -/
def nonmonotoneArmijoStep (τ σ : ℝ) (h : ℕ) : ℝ :=
  (σ ^ h) * τ

-- Semantic recall: `nonmonotoneArmijoReferenceValue` is the Chapter 2 owner for the bounded
-- recent-value window, `LineSearch.profile` is the chapter's canonical owner for the
-- one-dimensional search ray, and `HasGradientAt` is the generic calculus API that makes
-- `∇ f y` non-vacuous.

/-- The nonmonotone Armijo sufficient-decrease test expressed on the scaled search direction
`τ • d k`, with the trial parameter interpreted as the normalized backtracking factor. -/
def nonmonotoneArmijoBacktrackingAccepts
    (f : E → ℝ) (x g d : ℕ → E)
    (τ γ : ℝ) (m : ℕ → ℕ) (k : ℕ) (α : ℝ) (z : E) : Prop :=
  f z ≤
    nonmonotoneArmijoReferenceValue f x k (m k) +
      γ * α * inner ℝ (g k) (τ • d k)

/-- The nonmonotone Armijo sufficient-decrease test at iteration `k` and backtracking
exponent `h`. -/
def nonmonotoneArmijoAcceptsAtExponent
    (f : E → ℝ) (x g d : ℕ → E)
    (τ σ γ : ℝ) (m : ℕ → ℕ) (k h : ℕ) : Prop :=
  nonmonotoneArmijoBacktrackingAccepts f x g d τ γ m k (σ ^ h)
    (backtrackingTrialPoint (x k) (τ • d k) (fun h' ↦ σ ^ h') h)

/-- Unfolding `nonmonotoneArmijoAcceptsAtExponent` recovers the nonmonotone Armijo
sufficient-decrease inequality written with the explicit gradient data `g k`. -/
theorem nonmonotoneArmijoAcceptsAtExponent_iff
    {f : E → ℝ} {x g d : ℕ → E}
    {τ σ γ : ℝ} {m : ℕ → ℕ} {k h : ℕ} :
    nonmonotoneArmijoAcceptsAtExponent f x g d τ σ γ m k h ↔
      f (x k + nonmonotoneArmijoStep τ σ h • d k) ≤
        nonmonotoneArmijoReferenceValue f x k (m k) +
          γ * nonmonotoneArmijoStep τ σ h * inner ℝ (g k) (d k) := by
  simp [nonmonotoneArmijoAcceptsAtExponent, nonmonotoneArmijoBacktrackingAccepts,
    nonmonotoneArmijoStep, backtrackingTrialPoint, smul_smul, inner_smul_right, mul_assoc,
    mul_left_comm, mul_comm]

/-- `IsNonmonotoneArmijoLineSearch f x g d α τ σ γ M m exp` records the update rule
`x (k + 1) = x k + α k • d k`, the nonzero search directions, the admissible parameters
`τ > 0` and `γ ∈ (0, 1)`, the window-size recursion
`m (k + 1) ≤ min (m k + 1) M` with `m 0 = 0`, and the fact that `exp k` is the first
accepted exponent in the nonmonotone Armijo test computed from the explicit gradient
data `g k`, packaged through the chapter's canonical backtracking-line-search owner for
the geometric trial sequence `h ↦ σ ^ h` on the scaled direction `τ • d k` (which
therefore forces `σ ∈ (0, 1)`), with
`α k = nonmonotoneArmijoStep τ σ (exp k)`. -/
class IsNonmonotoneArmijoLineSearch
    (f : E → ℝ) (x g d : ℕ → E) (α : ℕ → ℝ)
    (τ σ γ : ℝ) (M : ℕ) (m exp : ℕ → ℕ) : Prop where
  direction_ne : ∀ k, d k ≠ 0
  update : ∀ k, x (k + 1) = x k + α k • d k
  tau_pos : 0 < τ
  gamma_mem_Ioo : γ ∈ Set.Ioo (0 : ℝ) 1
  m_zero : m 0 = 0
  m_step : ∀ k, m (k + 1) ≤ min (m k + 1) M
  alpha_eq : ∀ k, α k = nonmonotoneArmijoStep τ σ (exp k)
  backtrackingStep :
    ∀ k,
      IsBacktrackingLineSearchStep
        (nonmonotoneArmijoBacktrackingAccepts f x g d τ γ m k)
        (x k) (τ • d k) (fun h ↦ σ ^ h) (exp k)

/-- A nonmonotone Armijo line-search witness is proposition-valued, hence subsingleton. -/
instance isNonmonotoneArmijoLineSearchSubsingleton
    (f : E → ℝ) (x g d : ℕ → E) (α : ℕ → ℝ)
    (τ σ γ : ℝ) (M : ℕ) (m exp : ℕ → ℕ) :
    Subsingleton (IsNonmonotoneArmijoLineSearch f x g d α τ σ γ M m exp) := inferInstance

/-- The geometric backtracking owner in a nonmonotone Armijo run forces the shrink factor
`σ` to lie in `(0, 1)`. -/
theorem IsNonmonotoneArmijoLineSearch.sigma_mem_Ioo
    {f : E → ℝ} {x g d : ℕ → E} {α : ℕ → ℝ}
    {τ σ γ : ℝ} {M : ℕ} {m exp : ℕ → ℕ}
    (hLineSearch : IsNonmonotoneArmijoLineSearch f x g d α τ σ γ M m exp) :
    σ ∈ Set.Ioo (0 : ℝ) 1 := by
  constructor
  · simpa using (hLineSearch.backtrackingStep 0).step_pos 1
  · simpa using (hLineSearch.backtrackingStep 0).strictReduction 0

/-- The canonical backtracking owner carried by a nonmonotone Armijo run implies that
`exp k` satisfies the source-facing exponent-indexed acceptance test. -/
theorem IsNonmonotoneArmijoLineSearch.acceptsAtExponent
    {f : E → ℝ} {x g d : ℕ → E} {α : ℕ → ℝ}
    {τ σ γ : ℝ} {M : ℕ} {m exp : ℕ → ℕ}
    (hLineSearch : IsNonmonotoneArmijoLineSearch f x g d α τ σ γ M m exp) (k : ℕ) :
    nonmonotoneArmijoAcceptsAtExponent f x g d τ σ γ m k (exp k) := by
  simpa [nonmonotoneArmijoAcceptsAtExponent] using
    (hLineSearch.backtrackingStep k).accepts

/-- The canonical backtracking owner carried by a nonmonotone Armijo run recovers the
source-facing least-accepted-exponent statement. -/
theorem IsNonmonotoneArmijoLineSearch.isLeastAcceptedExponent
    {f : E → ℝ} {x g d : ℕ → E} {α : ℕ → ℝ}
    {τ σ γ : ℝ} {M : ℕ} {m exp : ℕ → ℕ}
    (hLineSearch : IsNonmonotoneArmijoLineSearch f x g d α τ σ γ M m exp) (k : ℕ) :
    IsLeast {h' : ℕ | nonmonotoneArmijoAcceptsAtExponent f x g d τ σ γ m k h'} (exp k) := by
  simpa [nonmonotoneArmijoAcceptsAtExponent] using
    (hLineSearch.backtrackingStep k).isLeastAcceptedIndex

/-- Any exponent smaller than the accepted one fails the source-facing nonmonotone Armijo
acceptance test. -/
theorem IsNonmonotoneArmijoLineSearch.not_acceptsAtExponent_of_lt
    {f : E → ℝ} {x g d : ℕ → E} {α : ℕ → ℝ}
    {τ σ γ : ℝ} {M : ℕ} {m exp : ℕ → ℕ} {k h : ℕ}
    (hLineSearch : IsNonmonotoneArmijoLineSearch f x g d α τ σ γ M m exp)
    (hh : h < exp k) :
    ¬ nonmonotoneArmijoAcceptsAtExponent f x g d τ σ γ m k h := by
  simpa [nonmonotoneArmijoAcceptsAtExponent] using
    (hLineSearch.backtrackingStep k).not_accepts_of_lt hh

/-- Any exponent satisfying the source-facing nonmonotone Armijo acceptance test is at least the
accepted exponent `exp k`. -/
theorem IsNonmonotoneArmijoLineSearch.le_of_acceptsAtExponent
    {f : E → ℝ} {x g d : ℕ → E} {α : ℕ → ℝ}
    {τ σ γ : ℝ} {M : ℕ} {m exp : ℕ → ℕ} {k h : ℕ}
    (hLineSearch : IsNonmonotoneArmijoLineSearch f x g d α τ σ γ M m exp)
    (hAccepts : nonmonotoneArmijoAcceptsAtExponent f x g d τ σ γ m k h) :
    exp k ≤ h := by
  simpa [nonmonotoneArmijoAcceptsAtExponent] using
    (hLineSearch.backtrackingStep k).le_of_accepts hAccepts

/-- Expanding `IsNonmonotoneArmijoLineSearch` gives the explicit update, the nonredundant
parameter data, the window recursion, the accepted step formula, and the canonical
backtracking-step owner from which `σ ∈ (0, 1)` is derived separately. -/
theorem isNonmonotoneArmijoLineSearch_iff
    {f : E → ℝ} {x g d : ℕ → E} {α : ℕ → ℝ}
    {τ σ γ : ℝ} {M : ℕ} {m exp : ℕ → ℕ} :
    IsNonmonotoneArmijoLineSearch f x g d α τ σ γ M m exp ↔
      (∀ k, d k ≠ 0) ∧
        (∀ k, x (k + 1) = x k + α k • d k) ∧
        0 < τ ∧
        γ ∈ Set.Ioo (0 : ℝ) 1 ∧
        m 0 = 0 ∧
        (∀ k, m (k + 1) ≤ min (m k + 1) M) ∧
        (∀ k, α k = nonmonotoneArmijoStep τ σ (exp k)) ∧
        ∀ k,
          IsBacktrackingLineSearchStep
            (nonmonotoneArmijoBacktrackingAccepts f x g d τ γ m k)
            (x k) (τ • d k) (fun h ↦ σ ^ h) (exp k) := by
  constructor
  · intro h
    exact ⟨h.direction_ne, h.update, h.tau_pos, h.gamma_mem_Ioo, h.m_zero, h.m_step,
      h.alpha_eq, h.backtrackingStep⟩
  · rintro ⟨hDirection, hUpdate, hTau, hGamma, hmZero, hmStep, hAlpha, hBacktracking⟩
    exact
      { direction_ne := hDirection
        update := hUpdate
        tau_pos := hTau
        gamma_mem_Ioo := hGamma
        m_zero := hmZero
        m_step := hmStep
        alpha_eq := hAlpha
        backtrackingStep := hBacktracking }

end NonmonotoneArmijo

section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable
  (f : E → ℝ) (x g d : ℕ → E) (α : ℕ → ℝ)
  (τ σ γ c1 c2 : ℝ) (M : ℕ) (m exp : ℕ → ℕ)

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
/-- Helper for Chapter02 Theorem 2.5.9: if every iterate in the current nonmonotone Armijo
window belongs to the initial sublevel set, then the reference value of that window is bounded by
the initial objective value. -/
lemma nonmonotoneArmijo_referenceValue_le_initialValue
    {k mk : ℕ}
    (h_mem :
      ∀ j ∈ nonmonotoneArmijoWindow k mk,
        x (k - j) ∈ initialSublevelSet f (x 0)) :
    nonmonotoneArmijoReferenceValue f x k mk ≤ f (x 0) := by
  -- The window maximum is bounded once every window entry is bounded by `f (x 0)`.
  rw [nonmonotoneArmijoReferenceValue_eq]
  exact Finset.sup'_le _ _ fun j hj ↦ h_mem j hj

/-- Chapter02 Theorem 2.5.9 (1): if `x`, `d`, and `α` satisfy the nonmonotone Armijo
line-search update with parameters `τ`, `σ`, `γ`, and memory bound `M`, and if the search
directions satisfy the descent bound
`inner ℝ (g k) (d k) ≤ -c1 * ‖g k‖^2` whenever
`x k ∈ initialSublevelSet f (x 0)`, then every iterate remains in
`initialSublevelSet f (x 0)`. This sublevel-invariance step uses only the update and accepted-step
data of the nonmonotone Armijo run together with the descent inequality; compactness,
gradient-regularity, and direction-norm hypotheses belong to later parts of the theorem,
not to this part `(1)`. -/
theorem nonmonotoneArmijoLineSearch_iterates_mem_initialSublevelSet
    (hc1 : 0 < c1)
    (h_descent :
      ∀ k,
        x k ∈ initialSublevelSet f (x 0) →
        inner ℝ (g k) (d k) ≤ -c1 * ‖g k‖ ^ (2 : ℕ))
    (h_lineSearch : IsNonmonotoneArmijoLineSearch f x g d α τ σ γ M m exp)
    (k : ℕ) : x k ∈ initialSublevelSet f (x 0) := by
  refine Nat.strong_induction_on k ?_
  intro k ih
  cases k with
  | zero =>
      -- The initial iterate belongs to its own initial sublevel set.
      simp [initialSublevelSet]
  | succ k =>
      have hk_mem : x k ∈ initialSublevelSet f (x 0) :=
        ih k (Nat.lt_succ_self k)
      have hAccepts : nonmonotoneArmijoAcceptsAtExponent f x g d τ σ γ m k (exp k) :=
        h_lineSearch.acceptsAtExponent k
      rw [nonmonotoneArmijoAcceptsAtExponent_iff] at hAccepts
      have hReference_le :
          nonmonotoneArmijoReferenceValue f x k (m k) ≤ f (x 0) := by
        -- Every window entry is an earlier iterate, so strong induction bounds each one.
        apply nonmonotoneArmijo_referenceValue_le_initialValue
          (f := f) (x := x) (k := k) (mk := m k)
        intro j hj
        exact ih (k - j) <| lt_of_le_of_lt (Nat.sub_le _ _) (Nat.lt_succ_self k)
      have hInner_nonpos : inner ℝ (g k) (d k) ≤ 0 := by
        have hNeg_nonpos : -c1 * ‖g k‖ ^ (2 : ℕ) ≤ 0 := by
          nlinarith [hc1, sq_nonneg ‖g k‖]
        exact le_trans (h_descent k hk_mem) hNeg_nonpos
      have hStep_nonneg : 0 ≤ nonmonotoneArmijoStep τ σ (exp k) := by
        have hSigma_pos : 0 < σ := h_lineSearch.sigma_mem_Ioo.1
        exact le_of_lt <| mul_pos (pow_pos hSigma_pos _) h_lineSearch.tau_pos
      have hCorrection_nonpos :
          γ * nonmonotoneArmijoStep τ σ (exp k) * inner ℝ (g k) (d k) ≤ 0 := by
        have hGamma_nonneg : 0 ≤ γ := le_of_lt h_lineSearch.gamma_mem_Ioo.1
        exact mul_nonpos_of_nonneg_of_nonpos
          (mul_nonneg hGamma_nonneg hStep_nonneg) hInner_nonpos
      -- The accepted step stays below the bounded reference value because the Armijo
      -- correction term is nonpositive on descent directions.
      calc
        f (x (k + 1)) = f (x k + nonmonotoneArmijoStep τ σ (exp k) • d k) := by
          rw [h_lineSearch.update k, h_lineSearch.alpha_eq k]
        _ ≤
            nonmonotoneArmijoReferenceValue f x k (m k) +
              γ * nonmonotoneArmijoStep τ σ (exp k) * inner ℝ (g k) (d k) :=
          hAccepts
        _ ≤ f (x 0) := by
          linarith [hReference_le, hCorrection_nonpos]

/-- Helper for Chapter02 Theorem 2.5.9: the bounded-memory nonmonotone Armijo reference values
form a stepwise antitone sequence. -/
lemma nonmonotoneArmijo_referenceValue_antitone
    (hc1 : 0 < c1)
    (h_descent :
      ∀ k,
        x k ∈ initialSublevelSet f (x 0) →
        inner ℝ (g k) (d k) ≤ -c1 * ‖g k‖ ^ (2 : ℕ))
    (h_lineSearch : IsNonmonotoneArmijoLineSearch f x g d α τ σ γ M m exp)
    (k : ℕ) :
    nonmonotoneArmijoReferenceValue f x (k + 1) (m (k + 1)) ≤
      nonmonotoneArmijoReferenceValue f x k (m k) := by
  have hk_mem :
      x k ∈ initialSublevelSet f (x 0) :=
    nonmonotoneArmijoLineSearch_iterates_mem_initialSublevelSet
      (f := f) (x := x) (g := g) (d := d) (α := α) (τ := τ) (σ := σ) (γ := γ)
      (c1 := c1) (M := M) (m := m) (exp := exp) hc1 h_descent h_lineSearch k
  have hAccepts : nonmonotoneArmijoAcceptsAtExponent f x g d τ σ γ m k (exp k) :=
    h_lineSearch.acceptsAtExponent k
  rw [nonmonotoneArmijoAcceptsAtExponent_iff] at hAccepts
  have hInner_nonpos : inner ℝ (g k) (d k) ≤ 0 := by
    have hNeg_nonpos : -c1 * ‖g k‖ ^ (2 : ℕ) ≤ 0 := by
      nlinarith [hc1, sq_nonneg ‖g k‖]
    exact le_trans (h_descent k hk_mem) hNeg_nonpos
  have hStep_nonneg : 0 ≤ nonmonotoneArmijoStep τ σ (exp k) := by
    have hSigma_pos : 0 < σ := h_lineSearch.sigma_mem_Ioo.1
    exact le_of_lt <| mul_pos (pow_pos hSigma_pos _) h_lineSearch.tau_pos
  have hCorrection_nonpos :
      γ * nonmonotoneArmijoStep τ σ (exp k) * inner ℝ (g k) (d k) ≤ 0 := by
    have hGamma_nonneg : 0 ≤ γ := le_of_lt h_lineSearch.gamma_mem_Ioo.1
    exact mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg hGamma_nonneg hStep_nonneg) hInner_nonpos
  rw [nonmonotoneArmijoReferenceValue_eq]
  apply Finset.sup'_le
  intro j hj
  rcases mem_nonmonotoneArmijoWindow.mp hj with ⟨hjk, hjm⟩
  cases j with
  | zero =>
      -- The newest value is controlled by the accepted Armijo decrease.
      calc
        f (x (k + 1)) = f (x k + nonmonotoneArmijoStep τ σ (exp k) • d k) := by
          rw [h_lineSearch.update k, h_lineSearch.alpha_eq k]
        _ ≤
            nonmonotoneArmijoReferenceValue f x k (m k) +
              γ * nonmonotoneArmijoStep τ σ (exp k) * inner ℝ (g k) (d k) :=
          hAccepts
        _ ≤ nonmonotoneArmijoReferenceValue f x k (m k) := by
          linarith
  | succ j =>
      -- Any older value in the new window already belonged to the previous window.
      have hjk' : j ≤ k := Nat.succ_le_succ_iff.mp hjk
      have hjm' : j ≤ m k := by
        have hm_step : m (k + 1) ≤ m k + 1 := le_trans (h_lineSearch.m_step k) (Nat.min_le_left _ _)
        exact Nat.succ_le_succ_iff.mp (le_trans hjm hm_step)
      have hj_mem : j ∈ nonmonotoneArmijoWindow k (m k) :=
        (mem_nonmonotoneArmijoWindow).2 ⟨hjk', hjm'⟩
      have hOld_le :
          f (x (k - j)) ≤ nonmonotoneArmijoReferenceValue f x k (m k) := by
        rw [nonmonotoneArmijoReferenceValue_eq]
        exact
          Finset.le_sup'
            (s := nonmonotoneArmijoWindow k (m k))
            (f := fun i ↦ f (x (k - i))) hj_mem
      simpa [Nat.succ_sub_succ_eq_sub] using hOld_le

end

section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable
  (f : E → ℝ) (x g d : ℕ → E) (α : ℕ → ℝ)
  (τ σ γ c1 c2 : ℝ) (M : ℕ) (m exp : ℕ → ℕ)

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
/-- Helper for Chapter02 Theorem 2.5.9: every bounded nonmonotone Armijo window contains an
actual iterate where the reference value is attained. -/
lemma nonmonotoneArmijo_reference_argmax
    (k : ℕ) :
    ∃ ell,
      k - m k ≤ ell ∧
        ell ≤ k ∧
          nonmonotoneArmijoReferenceValue f x k (m k) = f (x ell) := by
  rw [nonmonotoneArmijoReferenceValue_eq]
  obtain ⟨j, hj, hjmax⟩ :=
    Finset.exists_mem_eq_sup'
      (s := nonmonotoneArmijoWindow k (m k))
      (H := nonmonotoneArmijoWindow_nonempty k (m k))
      (f := fun i ↦ f (x (k - i)))
  rcases mem_nonmonotoneArmijoWindow.mp hj with ⟨hjk, hjm⟩
  refine ⟨k - j, Nat.sub_le_sub_left hjm k, Nat.sub_le _ _, ?_⟩
  simpa using hjmax

/-- Helper for Chapter02 Theorem 2.5.9: the bounded-memory reference values converge because
they form an antitone real sequence and each reference value is attained inside the compact
initial sublevel set. -/
lemma nonmonotoneArmijo_reference_value_converges
    (h_compact : IsCompact (initialSublevelSet f (x 0)))
    (h_hasGradient :
      ∀ y ∈ initialSublevelSet f (x 0), ∃ gy : E, HasGradientVectorAt f gy y)
    (h_mem : ∀ k, x k ∈ initialSublevelSet f (x 0))
    (h_reference_step :
      ∀ k,
        nonmonotoneArmijoReferenceValue f x (k + 1) (m (k + 1)) ≤
          nonmonotoneArmijoReferenceValue f x k (m k)) :
    ∃ cInf : ℝ,
      Tendsto (fun k ↦ nonmonotoneArmijoReferenceValue f x k (m k)) atTop (nhds cInf) := by
  let c : ℕ → ℝ := fun k ↦ nonmonotoneArmijoReferenceValue f x k (m k)
  have hc_antitone : Antitone c := by
    exact antitone_nat_of_succ_le h_reference_step
  have h_continuous :
      ContinuousOn f (initialSublevelSet f (x 0)) := by
    intro y hy
    rcases h_hasGradient y hy with ⟨gy, hgy⟩
    exact hgy.differentiableAt.continuousAt.continuousWithinAt
  have h_bddBelow_image :
      BddBelow (f '' initialSublevelSet f (x 0)) :=
    h_compact.bddBelow_image h_continuous
  have h_bddBelow_c : BddBelow (Set.range c) := by
    rcases h_bddBelow_image with ⟨b, hb⟩
    use b
    rintro _ ⟨k, rfl⟩
    rcases nonmonotoneArmijo_reference_argmax
        (f := f) (x := x) (m := m) k with ⟨ell, -, -, hell⟩
    have hell_mem : x ell ∈ initialSublevelSet f (x 0) := h_mem ell
    have hb_ell : b ≤ f (x ell) := by
      exact hb ⟨x ell, hell_mem, rfl⟩
    simpa [c, hell] using hb_ell
  refine ⟨⨅ k, c k, ?_⟩
  exact tendsto_atTop_ciInf hc_antitone h_bddBelow_c

/-- Helper for Chapter02 Theorem 2.5.9: after one full memory block, the later reference window
contains some accepted step whose Armijo correction is controlled by the drop of the reference
value. -/
lemma nonmonotoneArmijo_reference_drop_has_small_correction
    (h_reference_step :
      ∀ k,
        nonmonotoneArmijoReferenceValue f x (k + 1) (m (k + 1)) ≤
          nonmonotoneArmijoReferenceValue f x k (m k))
    (h_lineSearch : IsNonmonotoneArmijoLineSearch f x g d α τ σ γ M m exp)
    (k : ℕ) :
    ∃ i,
      k ≤ i ∧
        i ≤ k + M ∧
          γ * (α i * (- inner ℝ (g i) (d i))) ≤
            nonmonotoneArmijoReferenceValue f x k (m k) -
              nonmonotoneArmijoReferenceValue f x (k + M + 1) (m (k + M + 1)) := by
  let c : ℕ → ℝ := fun n ↦ nonmonotoneArmijoReferenceValue f x n (m n)
  have hc_antitone : Antitone c := by
    exact antitone_nat_of_succ_le h_reference_step
  have hm_bound : m (k + M + 1) ≤ M := by
    have hm_step : m (k + M + 1) ≤ min (m (k + M) + 1) M := by
      simpa [Nat.add_assoc] using h_lineSearch.m_step (k + M)
    exact le_trans hm_step (Nat.min_le_right _ _)
  rcases nonmonotoneArmijo_reference_argmax
      (f := f) (x := x) (m := m) (k + M + 1) with
    ⟨ell, hell_low, hell_hi, hell_eq⟩
  have hm_total : m (k + M + 1) ≤ k + M + 1 := by
    simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using
      le_trans hm_bound (Nat.le_add_left M (k + 1))
  have hEll_ge : k + 1 ≤ ell := by
    have hbase : k + 1 ≤ k + M + 1 - m (k + M + 1) := by
      exact (Nat.le_sub_iff_add_le hm_total).2 <| by
        simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using
          add_le_add_left hm_bound (k + 1)
    exact le_trans hbase hell_low
  let i : ℕ := ell - 1
  have hi_succ : i + 1 = ell := by
    dsimp [i]
    exact Nat.sub_add_cancel (le_trans (Nat.succ_le_succ (Nat.zero_le k)) hEll_ge)
  have hi_ge : k ≤ i := by
    dsimp [i]
    exact Nat.le_pred_of_lt (lt_of_lt_of_le (Nat.lt_succ_self k) hEll_ge)
  have hi_le : i ≤ k + M := by
    exact Nat.succ_le_succ_iff.mp <| by
      simpa [hi_succ] using hell_hi
  have hAccepts : nonmonotoneArmijoAcceptsAtExponent f x g d τ σ γ m i (exp i) :=
    h_lineSearch.acceptsAtExponent i
  rw [nonmonotoneArmijoAcceptsAtExponent_iff] at hAccepts
  have hAcceptedValue :
      f (x ell) ≤ c i + γ * α i * inner ℝ (g i) (d i) := by
    -- Rewrite the accepted trial at `i` as the actual iterate `x (i + 1) = x ell`.
    calc
      f (x ell) = f (x (i + 1)) := by rw [hi_succ]
      _ = f (x i + nonmonotoneArmijoStep τ σ (exp i) • d i) := by
        rw [h_lineSearch.update i, h_lineSearch.alpha_eq i]
      _ ≤ c i + γ * nonmonotoneArmijoStep τ σ (exp i) * inner ℝ (g i) (d i) :=
        hAccepts
      _ = c i + γ * α i * inner ℝ (g i) (d i) := by
        rw [h_lineSearch.alpha_eq i]
  have hci_le : c i ≤ c k := hc_antitone hi_ge
  refine ⟨i, hi_ge, hi_le, ?_⟩
  -- The later maximizing value is therefore controlled by the earlier reference drop and
  -- a single accepted Armijo correction inside the block `[k, k + M]`.
  have hLater_le :
      c (k + M + 1) ≤ c k + γ * α i * inner ℝ (g i) (d i) := by
    simpa [c, hell_eq] using
      le_trans hAcceptedValue
        (by
          simpa [add_comm, add_left_comm, add_assoc] using
            add_le_add_right hci_le (γ * α i * inner ℝ (g i) (d i)))
  linarith

/-- Helper for Chapter02 Theorem 2.5.9: if every base iterate in a full memory block
`[k, k + M]` carries a uniform positive lower bound on the Armijo correction term, then the
reference value after one whole memory window drops by at least `γ * η`. -/
lemma nonmonotoneArmijo_referenceDrop_ofUniformCorrectionLowerBound
    (h_reference_step :
      ∀ k,
        nonmonotoneArmijoReferenceValue f x (k + 1) (m (k + 1)) ≤
          nonmonotoneArmijoReferenceValue f x k (m k))
    (h_lineSearch : IsNonmonotoneArmijoLineSearch f x g d α τ σ γ M m exp)
    {η : ℝ} {k : ℕ}
    (h_corr :
      ∀ i,
        k ≤ i →
        i ≤ k + M →
        η ≤ α i * (-inner ℝ (g i) (d i))) :
    nonmonotoneArmijoReferenceValue f x (k + M + 1) (m (k + M + 1)) ≤
      nonmonotoneArmijoReferenceValue f x k (m k) - γ * η := by
  let c : ℕ → ℝ := fun n ↦ nonmonotoneArmijoReferenceValue f x n (m n)
  have hc_antitone : Antitone c := by
    exact antitone_nat_of_succ_le h_reference_step
  have hm_bound : m (k + M + 1) ≤ M := by
    have hm_step : m (k + M + 1) ≤ min (m (k + M) + 1) M := by
      simpa [Nat.add_assoc] using h_lineSearch.m_step (k + M)
    exact le_trans hm_step (Nat.min_le_right _ _)
  -- Every entry in the later reference window is the accepted step from some base point in the
  -- block `[k, k + M]`, so the whole later window lies below `c k - γ * η`.
  rw [nonmonotoneArmijoReferenceValue_eq]
  apply Finset.sup'_le
  intro j hj
  rcases mem_nonmonotoneArmijoWindow.mp hj with ⟨hjk, hjm⟩
  have hjM : j ≤ M := le_trans hjm hm_bound
  let i : ℕ := k + M - j
  have hi_lo : k ≤ i := by
    dsimp [i]
    omega
  have hi_hi : i ≤ k + M := by
    dsimp [i]
    omega
  have hi_succ : i + 1 = k + M + 1 - j := by
    dsimp [i]
    omega
  have hAccepts : nonmonotoneArmijoAcceptsAtExponent f x g d τ σ γ m i (exp i) :=
    h_lineSearch.acceptsAtExponent i
  rw [nonmonotoneArmijoAcceptsAtExponent_iff] at hAccepts
  have hci_le : c i ≤ c k := hc_antitone hi_lo
  have hcorr : η ≤ α i * (- inner ℝ (g i) (d i)) := h_corr i hi_lo hi_hi
  calc
    f (x (k + M + 1 - j)) = f (x (i + 1)) := by rw [hi_succ]
    _ = f (x i + nonmonotoneArmijoStep τ σ (exp i) • d i) := by
      rw [h_lineSearch.update i, h_lineSearch.alpha_eq i]
    _ ≤ c i + γ * nonmonotoneArmijoStep τ σ (exp i) * inner ℝ (g i) (d i) := hAccepts
    _ = c i + γ * α i * inner ℝ (g i) (d i) := by
      rw [h_lineSearch.alpha_eq i]
    _ ≤ c i - γ * η := by
      nlinarith [h_lineSearch.gamma_mem_Ioo.1, hcorr]
    _ ≤ c k - γ * η := by
      linarith

/-- Helper for Chapter02 Theorem 2.5.9: choosing one correction from each bounded memory block
produces a bounded-lag selector whose Armijo correction tends to zero. -/
lemma nonmonotoneArmijo_small_correction_selector_tendsto_zero
    (h_mem : ∀ k, x k ∈ initialSublevelSet f (x 0))
    (hc1 : 0 < c1)
    (h_descent :
      ∀ k,
        x k ∈ initialSublevelSet f (x 0) →
          inner ℝ (g k) (d k) ≤ -c1 * ‖g k‖ ^ (2 : ℕ))
    (h_reference_step :
      ∀ k,
        nonmonotoneArmijoReferenceValue f x (k + 1) (m (k + 1)) ≤
          nonmonotoneArmijoReferenceValue f x k (m k))
    (h_reference_tendsto :
      ∃ cInf : ℝ,
        Tendsto (fun k ↦ nonmonotoneArmijoReferenceValue f x k (m k)) atTop (nhds cInf))
    (h_lineSearch : IsNonmonotoneArmijoLineSearch f x g d α τ σ γ M m exp) :
    ∃ ψ : ℕ → ℕ,
      (∀ k, k ≤ ψ k ∧ ψ k ≤ k + M) ∧
        Tendsto
          (fun k ↦ α (ψ k) * (- inner ℝ (g (ψ k)) (d (ψ k))))
          atTop (nhds 0) := by
  classical
  let c : ℕ → ℝ := fun n ↦ nonmonotoneArmijoReferenceValue f x n (m n)
  obtain ⟨cInf, hcTendsto⟩ := h_reference_tendsto
  have hShift :
      Tendsto (fun k ↦ c (k + (M + 1))) atTop (nhds cInf) := by
    exact (Filter.tendsto_add_atTop_iff_nat (M + 1)).2 hcTendsto
  have hDrop :
      Tendsto (fun k ↦ c k - c (k + (M + 1))) atTop (nhds 0) := by
    simpa [c] using hcTendsto.sub hShift
  have hChoose :
      ∀ k,
        ∃ i,
          k ≤ i ∧
            i ≤ k + M ∧
              γ * (α i * (- inner ℝ (g i) (d i))) ≤ c k - c (k + (M + 1)) := by
    intro k
    simpa [c, Nat.add_assoc] using
      nonmonotoneArmijo_reference_drop_has_small_correction
        (f := f) (x := x) (g := g) (d := d) (α := α) (τ := τ) (σ := σ) (γ := γ)
        (M := M) (m := m) (exp := exp)
        h_reference_step h_lineSearch k
  choose ψ hψ_ge hψ_le hψ_drop using hChoose
  have hGamma_nonneg : 0 ≤ γ := le_of_lt h_lineSearch.gamma_mem_Ioo.1
  have hScaled :
      Tendsto
        (fun k ↦ γ * (α (ψ k) * (- inner ℝ (g (ψ k)) (d (ψ k)))))
        atTop (nhds 0) := by
    apply squeeze_zero
    · intro k
      have hAlpha_nonneg : 0 ≤ α (ψ k) := by
        rw [h_lineSearch.alpha_eq (ψ k), nonmonotoneArmijoStep]
        exact le_of_lt <| mul_pos (pow_pos h_lineSearch.sigma_mem_Ioo.1 _) h_lineSearch.tau_pos
      have hInner_nonpos : inner ℝ (g (ψ k)) (d (ψ k)) ≤ 0 := by
        have hNeg_nonpos : -c1 * ‖g (ψ k)‖ ^ (2 : ℕ) ≤ 0 := by
          nlinarith [hc1, sq_nonneg ‖g (ψ k)‖]
        exact le_trans (h_descent (ψ k) (h_mem (ψ k))) hNeg_nonpos
      have hCorrection_nonneg :
          0 ≤ α (ψ k) * (- inner ℝ (g (ψ k)) (d (ψ k))) := by
        exact mul_nonneg hAlpha_nonneg (neg_nonneg.mpr hInner_nonpos)
      exact mul_nonneg hGamma_nonneg hCorrection_nonneg
    · intro k
      exact hψ_drop k
    · exact hDrop
  use ψ
  constructor
  · intro k
    exact ⟨hψ_ge k, hψ_le k⟩
  · have hGamma_ne : γ ≠ 0 := ne_of_gt h_lineSearch.gamma_mem_Ioo.1
    have hRescaled :
        Tendsto
          (fun k ↦ γ⁻¹ * (γ * (α (ψ k) * (- inner ℝ (g (ψ k)) (d (ψ k))))))
          atTop (nhds 0) := by
      simpa using (tendsto_const_nhds.mul hScaled)
    simpa [mul_assoc, hGamma_ne] using hRescaled

/-- Helper for Chapter02 Theorem 2.5.9: there is a canonical bounded-lag selector `ψ` whose
small Armijo correction comes from the later reference-drop estimate, and this same selector
remembers the exact later attainer identity
`nonmonotoneArmijoReferenceValue f x (k + M + 1) (m (k + M + 1)) = f (x (ψ k + 1))`. -/
lemma nonmonotoneArmijo_smallCorrectionSelector_tendsto_zero_withReferenceAttainer
    {cInf : ℝ}
    (h_mem : ∀ k, x k ∈ initialSublevelSet f (x 0))
    (hc1 : 0 < c1)
    (h_descent :
      ∀ k,
        x k ∈ initialSublevelSet f (x 0) →
          inner ℝ (g k) (d k) ≤ -c1 * ‖g k‖ ^ (2 : ℕ))
    (h_reference_step :
      ∀ k,
        nonmonotoneArmijoReferenceValue f x (k + 1) (m (k + 1)) ≤
          nonmonotoneArmijoReferenceValue f x k (m k))
    (h_reference_tendsto :
      Tendsto (fun k ↦ nonmonotoneArmijoReferenceValue f x k (m k)) atTop (nhds cInf))
    (h_lineSearch : IsNonmonotoneArmijoLineSearch f x g d α τ σ γ M m exp) :
    ∃ ψ : ℕ → ℕ,
      (∀ k, k ≤ ψ k ∧ ψ k ≤ k + M) ∧
        Tendsto
          (fun k ↦ α (ψ k) * (- inner ℝ (g (ψ k)) (d (ψ k))))
          atTop
          (nhds 0) ∧
        ∀ k,
          nonmonotoneArmijoReferenceValue f x (k + M + 1) (m (k + M + 1)) =
            f (x (ψ k + 1)) := by
  classical
  let c : ℕ → ℝ := fun k ↦ nonmonotoneArmijoReferenceValue f x k (m k)
  have hc_antitone : Antitone c := by
    exact antitone_nat_of_succ_le h_reference_step
  have hShift :
      Tendsto (fun k ↦ c (k + (M + 1))) atTop (nhds cInf) := by
    exact (Filter.tendsto_add_atTop_iff_nat (M + 1)).2 h_reference_tendsto
  have hDrop :
      Tendsto (fun k ↦ c k - c (k + (M + 1))) atTop (nhds 0) := by
    simpa [c] using h_reference_tendsto.sub hShift
  have h_m_le_M : ∀ k, m k ≤ M := by
    intro k
    induction k with
    | zero =>
        simp [h_lineSearch.m_zero]
    | succ k ih =>
        exact le_trans (h_lineSearch.m_step k) (Nat.min_le_right _ _)
  let ell : ℕ → ℕ := fun k ↦
    Classical.choose
      (nonmonotoneArmijo_reference_argmax
        (f := f)
        (x := x)
        (m := m)
        (k + M + 1))
  let ψ : ℕ → ℕ := fun k ↦ ell k - 1
  have hEll_spec :
      ∀ k,
        k + M + 1 - m (k + M + 1) ≤ ell k ∧
          ell k ≤ k + M + 1 ∧
            c (k + M + 1) = f (x (ell k)) := by
    intro k
    simpa [c, ell] using
      (Classical.choose_spec
        (nonmonotoneArmijo_reference_argmax
          (f := f)
          (x := x)
          (m := m)
          (k + M + 1)))
  have hψ_bounds :
      ∀ k, k ≤ ψ k ∧ ψ k ≤ k + M := by
    intro k
    have hmM : m (k + M + 1) ≤ M := h_m_le_M (k + M + 1)
    have hm_total : m (k + M + 1) ≤ k + M + 1 := by
      simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using
        le_trans hmM (Nat.le_add_left M (k + 1))
    have hEll_ge : k + 1 ≤ ell k := by
      have hbase : k + 1 ≤ k + M + 1 - m (k + M + 1) := by
        exact (Nat.le_sub_iff_add_le hm_total).2 <| by
          simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using
            add_le_add_left hmM (k + 1)
      exact le_trans hbase (hEll_spec k).1
    have hEll_pos : 1 ≤ ell k := by
      exact le_trans (Nat.succ_le_succ (Nat.zero_le k)) hEll_ge
    have hψ_succ : ψ k + 1 = ell k := by
      dsimp [ψ]
      exact Nat.sub_add_cancel hEll_pos
    constructor
    · dsimp [ψ]
      exact Nat.le_pred_of_lt (lt_of_lt_of_le (Nat.lt_succ_self k) hEll_ge)
    · exact Nat.succ_le_succ_iff.mp <| by simpa [hψ_succ] using (hEll_spec k).2.1
  have hψ_attainer :
      ∀ k, c (k + M + 1) = f (x (ψ k + 1)) := by
    intro k
    have hmM : m (k + M + 1) ≤ M := h_m_le_M (k + M + 1)
    have hm_total : m (k + M + 1) ≤ k + M + 1 := by
      simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using
        le_trans hmM (Nat.le_add_left M (k + 1))
    have hEll_ge : k + 1 ≤ ell k := by
      have hbase : k + 1 ≤ k + M + 1 - m (k + M + 1) := by
        exact (Nat.le_sub_iff_add_le hm_total).2 <| by
          simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using
            add_le_add_left hmM (k + 1)
      exact le_trans hbase (hEll_spec k).1
    have hEll_pos : 1 ≤ ell k := by
      exact le_trans (Nat.succ_le_succ (Nat.zero_le k)) hEll_ge
    have hψ_succ : ψ k + 1 = ell k := by
      dsimp [ψ]
      exact Nat.sub_add_cancel hEll_pos
    simpa [c, hψ_succ] using (hEll_spec k).2.2
  have hψ_drop :
      ∀ k,
        γ * (α (ψ k) * (- inner ℝ (g (ψ k)) (d (ψ k)))) ≤
          c k - c (k + (M + 1)) := by
    intro k
    have hEll_ge' : k + 1 ≤ ell k := by
      have hmM : m (k + M + 1) ≤ M := h_m_le_M (k + M + 1)
      have hm_total : m (k + M + 1) ≤ k + M + 1 := by
        simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using
          le_trans hmM (Nat.le_add_left M (k + 1))
      have hbase : k + 1 ≤ k + M + 1 - m (k + M + 1) := by
        exact (Nat.le_sub_iff_add_le hm_total).2 <| by
          simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using
            add_le_add_left hmM (k + 1)
      exact le_trans hbase (hEll_spec k).1
    have hEll_pos : 1 ≤ ell k := by
      exact le_trans (Nat.succ_le_succ (Nat.zero_le k)) hEll_ge'
    have hψ_succ : ψ k + 1 = ell k := by
      dsimp [ψ]
      exact Nat.sub_add_cancel hEll_pos
    have hAccepts : nonmonotoneArmijoAcceptsAtExponent f x g d τ σ γ m (ψ k) (exp (ψ k)) :=
      h_lineSearch.acceptsAtExponent (ψ k)
    rw [nonmonotoneArmijoAcceptsAtExponent_iff] at hAccepts
    have hAcceptedValue :
        f (x (ell k)) ≤ c (ψ k) + γ * α (ψ k) * inner ℝ (g (ψ k)) (d (ψ k)) := by
      -- The canonical selector is the predecessor of the later reference attainer.
      calc
        f (x (ell k)) = f (x (ψ k + 1)) := by rw [hψ_succ]
        _ = f (x (ψ k) + nonmonotoneArmijoStep τ σ (exp (ψ k)) • d (ψ k)) := by
          rw [h_lineSearch.update (ψ k), h_lineSearch.alpha_eq (ψ k)]
        _ ≤ c (ψ k) + γ * nonmonotoneArmijoStep τ σ (exp (ψ k)) * inner ℝ (g (ψ k)) (d (ψ k)) :=
          hAccepts
        _ = c (ψ k) + γ * α (ψ k) * inner ℝ (g (ψ k)) (d (ψ k)) := by
          rw [h_lineSearch.alpha_eq (ψ k)]
    have hψ_ge : k ≤ ψ k := (hψ_bounds k).1
    have hci_le : c (ψ k) ≤ c k := hc_antitone hψ_ge
    have hLater_le :
        c (k + (M + 1)) ≤ c k + γ * α (ψ k) * inner ℝ (g (ψ k)) (d (ψ k)) := by
      calc
        c (k + (M + 1)) = f (x (ell k)) := by
          simpa [Nat.add_assoc, hψ_succ] using hψ_attainer k
        _ ≤ c (ψ k) + γ * α (ψ k) * inner ℝ (g (ψ k)) (d (ψ k)) := hAcceptedValue
        _ ≤ c k + γ * α (ψ k) * inner ℝ (g (ψ k)) (d (ψ k)) := by
          linarith
    linarith
  have hGamma_nonneg : 0 ≤ γ := le_of_lt h_lineSearch.gamma_mem_Ioo.1
  have hScaled :
      Tendsto
        (fun k ↦ γ * (α (ψ k) * (- inner ℝ (g (ψ k)) (d (ψ k)))))
        atTop
        (nhds 0) := by
    apply squeeze_zero
    · intro k
      have hAlpha_nonneg : 0 ≤ α (ψ k) := by
        rw [h_lineSearch.alpha_eq (ψ k), nonmonotoneArmijoStep]
        exact le_of_lt <| mul_pos (pow_pos h_lineSearch.sigma_mem_Ioo.1 _) h_lineSearch.tau_pos
      have hInner_nonpos : inner ℝ (g (ψ k)) (d (ψ k)) ≤ 0 := by
        have hNeg_nonpos : -c1 * ‖g (ψ k)‖ ^ (2 : ℕ) ≤ 0 := by
          nlinarith [hc1, sq_nonneg ‖g (ψ k)‖]
        exact le_trans (h_descent (ψ k) (h_mem (ψ k))) hNeg_nonpos
      have hCorrection_nonneg :
          0 ≤ α (ψ k) * (- inner ℝ (g (ψ k)) (d (ψ k))) := by
        exact mul_nonneg hAlpha_nonneg (neg_nonneg.mpr hInner_nonpos)
      exact mul_nonneg hGamma_nonneg hCorrection_nonneg
    · intro k
      exact hψ_drop k
    · exact hDrop
  have hGamma_ne : γ ≠ 0 := ne_of_gt h_lineSearch.gamma_mem_Ioo.1
  have hRescaled :
      Tendsto
        (fun k ↦ γ⁻¹ * (γ * (α (ψ k) * (- inner ℝ (g (ψ k)) (d (ψ k))))))
        atTop
        (nhds 0) := by
    simpa using (tendsto_const_nhds.mul hScaled)
  refine ⟨ψ, hψ_bounds, ?_, ?_⟩
  · simpa [mul_assoc, hGamma_ne] using hRescaled
  · intro k
    simpa [c, Nat.add_assoc] using hψ_attainer k

omit f x τ σ γ c1 c2 m exp in
/-- Helper for Chapter02 Theorem 2.5.9: composing the bounded-lag small-correction selector
with the convergent subsequence keeps the same bounded-window control and transports the
vanishing Armijo correction onto the selected cluster branch. -/
lemma nonmonotoneArmijo_selector_cluster_correction_tendsto_zero
    {φ ψ : ℕ → ℕ}
    (hψ : ∀ k, k ≤ ψ k ∧ ψ k ≤ k + M)
    (h_small :
      Tendsto
        (fun k ↦ α (ψ k) * (-inner ℝ (g (ψ k)) (d (ψ k))))
        atTop (nhds 0))
    (hφ : StrictMono φ) :
    ∃ θ : ℕ → ℕ,
      (∀ n, φ n ≤ θ n ∧ θ n ≤ φ n + M) ∧
        Tendsto
          (fun n ↦ α (θ n) * (-inner ℝ (g (θ n)) (d (θ n))))
          atTop (nhds 0) := by
  let θ : ℕ → ℕ := fun n ↦ ψ (φ n)
  use θ
  constructor
  · intro n
    -- The composed selector still lands in the same bounded memory window.
    simpa [θ] using hψ (φ n)
  · -- The zero-correction limit composes with the strictly monotone subsequence `φ`.
    change Tendsto
      ((fun k ↦ α (ψ k) * (-inner ℝ (g (ψ k)) (d (ψ k)))) ∘ φ)
      atTop (nhds 0)
    exact h_small.comp hφ.tendsto_atTop

/-- Helper for Chapter02 Theorem 2.5.9: a positive quadratic lower bound against a scalar
sequence tending to `0` forces the underlying quantity to tend to `0`. -/
lemma nonmonotoneArmijo_tendsto_zero_of_mul_sq_le_of_tendsto_zero
    {a : ℝ} (ha : 0 < a) {u v : ℕ → ℝ}
    (hbound : ∀ k, a * u k ^ (2 : ℕ) ≤ v k)
    (hv : Tendsto v atTop (nhds 0)) :
    Tendsto u atTop (nhds 0) := by
  -- First transport the zero limit onto the nonnegative quadratic lower bound.
  have hau_sq : Tendsto (fun k ↦ a * u k ^ (2 : ℕ)) atTop (nhds 0) := by
    apply squeeze_zero
    · intro k
      positivity
    · exact hbound
    · exact hv
  have hu_sq : Tendsto (fun k ↦ u k ^ (2 : ℕ)) atTop (nhds 0) := by
    simpa [one_div, ha.ne', mul_assoc] using
      ((tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ 1 / a) atTop (nhds (1 / a))).mul hau_sq)
  -- Then take square roots to pass from `u^2 → 0` to `|u| → 0`.
  have hu_abs : Tendsto (fun k ↦ |u k|) atTop (nhds 0) := by
    simpa [Real.sqrt_sq_eq_abs] using Filter.Tendsto.sqrt hu_sq
  exact (tendsto_zero_iff_abs_tendsto_zero _).2 hu_abs

/-- Helper for Chapter02 Theorem 2.5.9: once the selected Armijo correction tends to `0`, the
actual selector step gaps `dist (x (θ n + 1)) (x (θ n))` also tend to `0`. -/
lemma nonmonotoneArmijo_theta_step_gap_tendsto_zero
    {θ : ℕ → ℕ}
    (h_mem : ∀ k, x k ∈ initialSublevelSet f (x 0))
    (hc1 : 0 < c1) (hc2 : 0 < c2)
    (h_descent :
      ∀ k,
        x k ∈ initialSublevelSet f (x 0) →
          inner ℝ (g k) (d k) ≤ -c1 * ‖g k‖ ^ (2 : ℕ))
    (h_dir_bound :
      ∀ k,
        x k ∈ initialSublevelSet f (x 0) →
          ‖d k‖ ≤ c2 * ‖g k‖)
    (h_lineSearch : IsNonmonotoneArmijoLineSearch f x g d α τ σ γ M m exp)
    (h_small :
      Tendsto
        (fun n ↦ α (θ n) * (-inner ℝ (g (θ n)) (d (θ n))))
        atTop (nhds 0)) :
    Tendsto (fun n ↦ dist (x (θ n + 1)) (x (θ n))) atTop (nhds 0) := by
  have hScaled :
      Tendsto
        (fun n ↦ (τ * c2 ^ (2 : ℕ)) *
          (α (θ n) * (-inner ℝ (g (θ n)) (d (θ n)))))
        atTop (nhds 0) := by
    simpa [mul_assoc] using
      ((tendsto_const_nhds :
          Tendsto (fun _ : ℕ ↦ τ * c2 ^ (2 : ℕ)) atTop (nhds (τ * c2 ^ (2 : ℕ)))).mul h_small)
  have hStepSqBound :
      ∀ n,
        c1 * dist (x (θ n + 1)) (x (θ n)) ^ (2 : ℕ) ≤
          (τ * c2 ^ (2 : ℕ)) * (α (θ n) * (- inner ℝ (g (θ n)) (d (θ n)))) := by
    intro n
    have hn_mem : x (θ n) ∈ initialSublevelSet f (x 0) := h_mem (θ n)
    have hAlpha_nonneg : 0 ≤ α (θ n) := by
      rw [h_lineSearch.alpha_eq (θ n), nonmonotoneArmijoStep]
      exact le_of_lt <| mul_pos (pow_pos h_lineSearch.sigma_mem_Ioo.1 _) h_lineSearch.tau_pos
    have hAlpha_le_tau : α (θ n) ≤ τ := by
      rw [h_lineSearch.alpha_eq (θ n), nonmonotoneArmijoStep]
      have hPow_le_one :
          σ ^ exp (θ n) ≤ 1 := by
        exact
          pow_le_one₀
            (le_of_lt h_lineSearch.sigma_mem_Ioo.1)
            (le_of_lt h_lineSearch.sigma_mem_Ioo.2)
      calc
        σ ^ exp (θ n) * τ ≤ 1 * τ := by
          exact mul_le_mul_of_nonneg_right hPow_le_one (le_of_lt h_lineSearch.tau_pos)
        _ = τ := by ring
    have hDir_sq :
        ‖d (θ n)‖ ^ (2 : ℕ) ≤ c2 ^ (2 : ℕ) * ‖g (θ n)‖ ^ (2 : ℕ) := by
      have hDir_sq_raw :
          ‖d (θ n)‖ ^ (2 : ℕ) ≤ (c2 * ‖g (θ n)‖) ^ (2 : ℕ) := by
        exact sq_le_sq.mpr <| by
          simpa [abs_of_nonneg (norm_nonneg _),
            abs_of_nonneg (mul_nonneg (le_of_lt hc2) (norm_nonneg _))] using
            h_dir_bound (θ n) hn_mem
      simpa [pow_two, mul_assoc, mul_left_comm, mul_comm] using hDir_sq_raw
    have hDescent_sq :
        c1 * ‖g (θ n)‖ ^ (2 : ℕ) ≤ - inner ℝ (g (θ n)) (d (θ n)) := by
      nlinarith [h_descent (θ n) hn_mem]
    have hDist_eq :
        dist (x (θ n + 1)) (x (θ n)) = α (θ n) * ‖d (θ n)‖ := by
      have hDist_eq_abs :
          dist (x (θ n + 1)) (x (θ n)) = |α (θ n)| * ‖d (θ n)‖ := by
        rw [dist_eq_norm, h_lineSearch.update (θ n), add_sub_cancel_left, norm_smul,
          Real.norm_eq_abs]
      calc
        dist (x (θ n + 1)) (x (θ n)) = |α (θ n)| * ‖d (θ n)‖ := hDist_eq_abs
        _ = α (θ n) * ‖d (θ n)‖ := by rw [abs_of_nonneg hAlpha_nonneg]
    have hAlpha_sq : α (θ n) ^ (2 : ℕ) ≤ τ * α (θ n) := by
      nlinarith [hAlpha_nonneg, hAlpha_le_tau]
    have hDist_sq :
        dist (x (θ n + 1)) (x (θ n)) ^ (2 : ℕ) =
          α (θ n) ^ (2 : ℕ) * ‖d (θ n)‖ ^ (2 : ℕ) := by
      rw [hDist_eq, pow_two, pow_two]
      ring
    have hDir_scaled :
        α (θ n) ^ (2 : ℕ) * ‖d (θ n)‖ ^ (2 : ℕ) ≤
          α (θ n) ^ (2 : ℕ) * (c2 ^ (2 : ℕ) * ‖g (θ n)‖ ^ (2 : ℕ)) := by
      exact mul_le_mul_of_nonneg_left hDir_sq (by positivity)
    have hAlpha_scaled :
        α (θ n) ^ (2 : ℕ) * (c2 ^ (2 : ℕ) * ‖g (θ n)‖ ^ (2 : ℕ)) ≤
          (τ * α (θ n)) * (c2 ^ (2 : ℕ) * ‖g (θ n)‖ ^ (2 : ℕ)) := by
      exact mul_le_mul_of_nonneg_right hAlpha_sq (by positivity)
    have hDescent_scaled :
        (τ * α (θ n) * c2 ^ (2 : ℕ)) * (c1 * ‖g (θ n)‖ ^ (2 : ℕ)) ≤
          (τ * α (θ n) * c2 ^ (2 : ℕ)) * (- inner ℝ (g (θ n)) (d (θ n))) := by
      have hCoeff_nonneg : 0 ≤ τ * α (θ n) * c2 ^ (2 : ℕ) := by
        exact mul_nonneg
          (mul_nonneg (le_of_lt h_lineSearch.tau_pos) hAlpha_nonneg)
          (by positivity)
      exact mul_le_mul_of_nonneg_left hDescent_sq hCoeff_nonneg
    calc
      c1 * dist (x (θ n + 1)) (x (θ n)) ^ (2 : ℕ) =
          c1 * (α (θ n) ^ (2 : ℕ) * ‖d (θ n)‖ ^ (2 : ℕ)) := by
        rw [hDist_sq]
      _ ≤ c1 * (α (θ n) ^ (2 : ℕ) * (c2 ^ (2 : ℕ) * ‖g (θ n)‖ ^ (2 : ℕ))) := by
        exact mul_le_mul_of_nonneg_left hDir_scaled (le_of_lt hc1)
      _ ≤ c1 * ((τ * α (θ n)) * (c2 ^ (2 : ℕ) * ‖g (θ n)‖ ^ (2 : ℕ))) := by
        exact mul_le_mul_of_nonneg_left hAlpha_scaled (le_of_lt hc1)
      _ = (τ * α (θ n) * c2 ^ (2 : ℕ)) * (c1 * ‖g (θ n)‖ ^ (2 : ℕ)) := by ring
      _ ≤ (τ * α (θ n) * c2 ^ (2 : ℕ)) * (- inner ℝ (g (θ n)) (d (θ n))) :=
        hDescent_scaled
      _ = (τ * c2 ^ (2 : ℕ)) * (α (θ n) * (- inner ℝ (g (θ n)) (d (θ n)))) := by ring
  exact
    nonmonotoneArmijo_tendsto_zero_of_mul_sq_le_of_tendsto_zero
      (a := c1) hc1 hStepSqBound hScaled

/-- Helper for Chapter02 Theorem 2.5.9: shifting the cluster branch by a fixed offset still
has a bounded-lag selector whose adjacent step gaps tend to `0`. -/
lemma nonmonotoneArmijo_shiftedSelectorStepGap_tendsto_zero
    {φ ψ : ℕ → ℕ}
    (h_mem : ∀ k, x k ∈ initialSublevelSet f (x 0))
    (hc1 : 0 < c1) (hc2 : 0 < c2)
    (h_descent :
      ∀ k,
        x k ∈ initialSublevelSet f (x 0) →
          inner ℝ (g k) (d k) ≤ -c1 * ‖g k‖ ^ (2 : ℕ))
    (h_dir_bound :
      ∀ k,
        x k ∈ initialSublevelSet f (x 0) →
          ‖d k‖ ≤ c2 * ‖g k‖)
    (h_lineSearch : IsNonmonotoneArmijoLineSearch f x g d α τ σ γ M m exp)
    (hψ : ∀ k, k ≤ ψ k ∧ ψ k ≤ k + M)
    (h_small :
      Tendsto
        (fun k ↦ α (ψ k) * (-inner ℝ (g (ψ k)) (d (ψ k))))
        atTop
        (nhds 0))
    (hφ : StrictMono φ)
    (j : ℕ) :
    ∃ θ : ℕ → ℕ,
      (∀ n, φ n + j ≤ θ n ∧ θ n ≤ φ n + j + M) ∧
        Tendsto (fun n ↦ dist (x (θ n + 1)) (x (θ n))) atTop (nhds 0) := by
  have hShift : StrictMono (fun n ↦ φ n + j) := by
    intro a b hab
    exact Nat.add_lt_add_right (hφ hab) j
  obtain ⟨θ, hθ_bounds, hθ_small⟩ :=
    nonmonotoneArmijo_selector_cluster_correction_tendsto_zero
      (α := α) (g := g) (d := d) (M := M) hψ h_small hShift
  refine ⟨θ, ?_, ?_⟩
  · intro n
    simpa [Nat.add_assoc] using hθ_bounds n
  · -- The shifted selector inherits vanishing adjacent gaps from the same small-correction
    -- estimate used for the unshifted branch.
    exact nonmonotoneArmijo_theta_step_gap_tendsto_zero
      (f := f) (x := x) (g := g) (d := d) (α := α) (τ := τ) (σ := σ) (γ := γ)
      (c1 := c1) (c2 := c2) (M := M) (m := m) (exp := exp)
      h_mem hc1 hc2 h_descent h_dir_bound h_lineSearch hθ_small

/-- Helper for Chapter02 Theorem 2.5.9: if one recorded gradient is already zero, then the
direction bound and the update rule force the whole tail to stay fixed, so every accumulation
point equals that stationary iterate. -/
lemma nonmonotoneArmijo_stationary_of_zero_iterate_gradient
    (h_mem : ∀ k, x k ∈ initialSublevelSet f (x 0))
    (h_iterateGradient :
      ∀ k,
        x k ∈ initialSublevelSet f (x 0) →
          HasGradientVectorAt f (g k) (x k))
    (h_dir_bound :
      ∀ k,
        x k ∈ initialSublevelSet f (x 0) →
          ‖d k‖ ≤ c2 * ‖g k‖)
    (h_lineSearch : IsNonmonotoneArmijoLineSearch f x g d α τ σ γ M m exp)
    {xBar : E} {φ : ℕ → ℕ}
    (hφ : StrictMono φ)
    (h_tendsto : Tendsto (x ∘ φ) atTop (nhds xBar))
    {k0 : ℕ}
    (hk0 : g k0 = 0) :
    IsStationaryPoint f xBar := by
  have hk0_mem : x k0 ∈ initialSublevelSet f (x 0) := h_mem k0
  have hGrad_zero_k0 : HasGradientVectorAt f (0 : E) (x k0) := by
    -- Rewriting the recorded zero gradient turns the iterate-gradient witness into the
    -- zero derivative required for stationarity at `x k0`.
    simpa [hk0] using h_iterateGradient k0 hk0_mem
  have hStationary_k0 : IsStationaryPoint f (x k0) := by
    simpa [HasGradientVectorAt, IsStationaryPoint] using hGrad_zero_k0
  have h_tail :
      ∀ t : ℕ, k0 ≤ t → x t = x k0 := by
    intro t htk0
    rcases Nat.exists_eq_add_of_le htk0 with ⟨j, rfl⟩
    induction j with
    | zero =>
        rfl
    | succ j ih =>
        have hmem_j : x (k0 + j) ∈ initialSublevelSet f (x 0) := by
          simpa [ih (Nat.le_add_right k0 j)] using hk0_mem
        have hGrad_j : HasGradientVectorAt f (g (k0 + j)) (x k0) := by
          simpa [ih (Nat.le_add_right k0 j)] using h_iterateGradient (k0 + j) hmem_j
        have hg_zero : g (k0 + j) = 0 := by
          have hDerivEq :
              InnerProductSpace.toDualMap ℝ E (g (k0 + j)) =
                InnerProductSpace.toDualMap ℝ E (0 : E) := by
            exact hGrad_j.hasFDerivAt.unique hGrad_zero_k0.hasFDerivAt
          exact (InnerProductSpace.toDualMap ℝ E).injective hDerivEq
        have hDir_zero : d (k0 + j) = 0 := by
          have hDir_norm : ‖d (k0 + j)‖ ≤ 0 := by
            simpa [hg_zero] using h_dir_bound (k0 + j) hmem_j
          exact norm_eq_zero.mp <| le_antisymm hDir_norm (norm_nonneg _)
        -- Once the search direction vanishes, the line-search update leaves the iterate fixed.
        calc
          x (k0 + (j + 1)) = x (k0 + j + 1) := by simp [Nat.add_assoc]
          _ = x (k0 + j) + α (k0 + j) • d (k0 + j) := h_lineSearch.update (k0 + j)
          _ = x (k0 + j) := by simp [hDir_zero]
          _ = x k0 := ih (Nat.le_add_right k0 j)
  have h_subseq_const :
      Tendsto (x ∘ φ) atTop (nhds (x k0)) := by
    have h_eventually_eq :
        (fun _ : ℕ ↦ x k0) =ᶠ[atTop] x ∘ φ := by
      filter_upwards [Filter.eventually_ge_atTop k0] with i hi
      symm
      exact h_tail (φ i) (le_trans hi (hφ.id_le i))
    exact Tendsto.congr' h_eventually_eq tendsto_const_nhds
  have hxBar_eq : xBar = x k0 :=
    tendsto_nhds_unique h_tendsto h_subseq_const
  simpa [hxBar_eq] using hStationary_k0

omit [InnerProductSpace ℝ E] in
/-- Helper for Chapter02 Theorem 2.5.9: a nonzero gradient at `xBar` stays uniformly bounded
away from `0` on a sufficiently small neighborhood inside the initial sublevel set. -/
lemma nonmonotoneArmijo_gradientNormLowerBoundNearNonstationaryPoint
    (grad : E → E)
    (h_gradUniform : UniformContinuousOn grad (initialSublevelSet f (x 0)))
    {xBar : E}
    (hxBar_mem : xBar ∈ initialSublevelSet f (x 0))
    (hgrad_ne : grad xBar ≠ 0) :
    ∃ ε > 0, ∃ δ > 0,
      ∀ y ∈ initialSublevelSet f (x 0), dist y xBar < δ → ε ≤ ‖grad y‖ := by
  let ε : ℝ := ‖grad xBar‖ / 2
  have hε_pos : 0 < ε := by
    have hgrad_norm_pos : 0 < ‖grad xBar‖ := norm_pos_iff.mpr hgrad_ne
    dsimp [ε]
    linarith
  rcases (Metric.uniformContinuousOn_iff.mp h_gradUniform) ε hε_pos with ⟨δ, hδ_pos, hδ⟩
  refine ⟨ε, hε_pos, δ, hδ_pos, ?_⟩
  intro y hy hy_close
  have hgrad_close : dist (grad y) (grad xBar) < ε := hδ y hy xBar hxBar_mem hy_close
  have htriangle : ‖grad xBar‖ ≤ ‖grad xBar - grad y‖ + ‖grad y‖ := by
    calc
      ‖grad xBar‖ = ‖(grad xBar - grad y) + grad y‖ := by rw [sub_add_cancel]
      _ ≤ ‖grad xBar - grad y‖ + ‖grad y‖ := norm_add_le _ _
  have hclose_norm : ‖grad xBar - grad y‖ < ε := by
    simpa [dist_eq_norm, norm_sub_rev] using hgrad_close
  have hclose_le : ‖grad xBar - grad y‖ ≤ ε := le_of_lt hclose_norm
  dsimp [ε] at hclose_le htriangle hε_pos ⊢
  nlinarith

omit [InnerProductSpace ℝ E] in
/-- Helper for Chapter02 Theorem 2.5.9: uniform continuity also gives a local upper bound for
the gradient field on a small neighborhood of `xBar` inside the initial sublevel set. -/
lemma nonmonotoneArmijo_gradientNormUpperBoundNearAccumulationPoint
    (grad : E → E)
    (h_gradUniform : UniformContinuousOn grad (initialSublevelSet f (x 0)))
    {xBar : E}
    (hxBar_mem : xBar ∈ initialSublevelSet f (x 0)) :
    ∃ G > 0, ∃ δ > 0,
      ∀ y ∈ initialSublevelSet f (x 0), dist y xBar < δ → ‖grad y‖ ≤ G := by
  let G : ℝ := ‖grad xBar‖ + 1
  rcases (Metric.uniformContinuousOn_iff.mp h_gradUniform) 1 zero_lt_one with
    ⟨δ, hδ_pos, hδ⟩
  have hG_pos : 0 < G := by
    positivity
  refine ⟨G, hG_pos, δ, hδ_pos, ?_⟩
  intro y hy hy_close
  have hgrad_close : dist (grad y) (grad xBar) < 1 := hδ y hy xBar hxBar_mem hy_close
  have hgrad_close_le : ‖grad y - grad xBar‖ ≤ 1 := by
    have hgrad_close_norm : ‖grad y - grad xBar‖ < 1 := by
      simpa [dist_eq_norm] using hgrad_close
    exact le_of_lt hgrad_close_norm
  -- The local oscillation bound controls the whole norm by comparing with `grad xBar`.
  calc
    ‖grad y‖ = ‖(grad y - grad xBar) + grad xBar‖ := by
      rw [sub_add_cancel]
    _ ≤ ‖grad y - grad xBar‖ + ‖grad xBar‖ := norm_add_le _ _
    _ ≤ 1 + ‖grad xBar‖ := by linarith
    _ = G := by
      dsimp [G]
      ring

/-- Helper for Chapter02 Theorem 2.5.9: a gradient-vector witness at the ray point
`x + t • d` differentiates the scalar line-search objective without requiring
`[CompleteSpace E]`. -/
theorem deriv_lineSearchObjective_apply_of_hasGradientVectorAt
    {f : E → ℝ} {g x d : E} {t : ℝ}
    (hGrad : HasGradientVectorAt f g (x + t • d)) :
    deriv (LineSearch.profile f x d) t = inner ℝ g d := by
  -- Differentiate the affine ray and compose it with the recorded Fréchet derivative.
  change deriv (f ∘ fun s : ℝ ↦ x + s • d) t = inner ℝ g d
  have hRay : HasDerivAt (fun s : ℝ ↦ x + s • d) d t := by
    simpa [one_smul] using ((hasDerivAt_id' t).smul_const d).const_add x
  simpa [InnerProductSpace.toDualMap_apply_apply] using
    (hGrad.hasFDerivAt.comp_hasDerivAt t hRay).deriv

omit [InnerProductSpace ℝ E] in
/-- Helper for Chapter02 Theorem 2.5.9: a continuous ray into a closed set keeps its endpoint
once every strict-left point of the prefix already lies in that set. -/
lemma closedRayEndpointMemOfLeftPrefix
    {C : Set E} {ray : ℝ → E} {τ : ℝ}
    (hC_closed : IsClosed C)
    (hτ_pos : 0 < τ)
    (hRayCont : Continuous ray)
    (hleft :
      ∀ s ∈ Set.Icc (0 : ℝ) τ, s < τ → ray s ∈ C) :
    ray τ ∈ C := by
  let seq : ℕ → ℝ := fun n ↦ τ - (τ / 2) * ((n + 1 : ℝ)⁻¹)
  have hseq_mem : ∀ n : ℕ, seq n ∈ Set.Icc (0 : ℝ) τ := by
    intro n
    have hden_ge : (1 : ℝ) ≤ (n + 1 : ℝ) := by
      exact_mod_cast Nat.succ_le_succ (Nat.zero_le n)
    have hdiv_le_one : ((n + 1 : ℝ)⁻¹) ≤ 1 := by
      exact inv_le_one_of_one_le₀ hden_ge
    constructor
    · -- The left-approximating sequence stays above `τ / 2`.
      dsimp [seq]
      nlinarith
    · -- The same sequence stays below `τ`.
      dsimp [seq]
      have hterm_nonneg : 0 ≤ (τ / 2) * ((n + 1 : ℝ)⁻¹) := by
        positivity
      exact sub_le_self _ hterm_nonneg
  have hseq_lt : ∀ n : ℕ, seq n < τ := by
    intro n
    have hterm_pos : 0 < (τ / 2) * ((n + 1 : ℝ)⁻¹) := by
      positivity
    dsimp [seq]
    linarith
  have hseq_tendsto : Tendsto seq atTop (nhds τ) := by
    have hInv_shift :
        Tendsto (fun n : ℕ ↦ ((n + 1 : ℝ)⁻¹)) atTop (nhds 0) := by
      simpa [one_div] using
        (tendsto_one_div_add_atTop_nhds_zero_nat :
          Tendsto (fun n : ℕ ↦ (1 : ℝ) / (n + 1)) atTop (nhds 0))
    have hterm_tendsto :
        Tendsto (fun n : ℕ ↦ (τ / 2) * ((n + 1 : ℝ)⁻¹)) atTop (nhds 0) := by
      simpa using (tendsto_const_nhds.mul hInv_shift)
    -- The scalar prefix times converge to the endpoint from the left.
    dsimp [seq]
    simpa using tendsto_const_nhds.sub hterm_tendsto
  have hRay_tendsto :
      Tendsto (fun n : ℕ ↦ ray (seq n)) atTop (nhds (ray τ)) :=
    hRayCont.continuousAt.tendsto.comp hseq_tendsto
  have hRay_mem : ∀ n : ℕ, ray (seq n) ∈ C := by
    intro n
    exact hleft (seq n) (hseq_mem n) (hseq_lt n)
  -- Closedness passes the left-limit membership to the endpoint.
  exact hC_closed.mem_of_tendsto hRay_tendsto (Filter.Eventually.of_forall hRay_mem)

omit [InnerProductSpace ℝ E] in
/-- Helper for Chapter02 Theorem 2.5.9: uniform continuity on the initial sublevel set yields a
closed-ball modulus with a non-strict distance bound. -/
private lemma uniformContinuousOn_norm_sub_le_of_dist_le
    {grad : E → E}
    (h_gradUniform : UniformContinuousOn grad (initialSublevelSet f (x 0)))
    {η : ℝ}
    (hη : 0 < η) :
    ∃ δ > 0, ∀ ⦃y z : E⦄,
      y ∈ initialSublevelSet f (x 0) →
      z ∈ initialSublevelSet f (x 0) →
      dist y z ≤ δ →
      ‖grad y - grad z‖ ≤ η := by
  rcases (Metric.uniformContinuousOn_iff.mp h_gradUniform) η hη with ⟨δ, hδ_pos, hδ_spec⟩
  have hHalf_pos : 0 < δ / 2 := by
    positivity
  refine ⟨δ / 2, hHalf_pos, ?_⟩
  intro y z hy hz hdist
  have hdist_lt : dist y z < δ := by
    linarith
  have hclose : dist (grad y) (grad z) < η := hδ_spec y hy z hz hdist_lt
  simpa [dist_eq_norm] using le_of_lt hclose

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
/-- Helper for Chapter02 Theorem 2.5.9: every scalar time strictly below the supremum of a
downward-closed good-prefix family already belongs to one previously verified prefix. -/
private lemma goodPrefixMemOfLtCsSup
    (ray : ℝ → E)
    (Good : ℝ → Prop)
    (hGood_nonempty : ∃ β : ℝ, Good β)
    (hGood_prefix :
      ∀ ⦃β s : ℝ⦄, Good β → s ∈ Set.Icc (0 : ℝ) β → ray s ∈ initialSublevelSet f (x 0))
    {s : ℝ}
    (hs_nonneg : 0 ≤ s)
    (hs_lt : s < sSup {β : ℝ | Good β}) :
    ray s ∈ initialSublevelSet f (x 0) := by
  let S : Set ℝ := {β : ℝ | Good β}
  have hS_nonempty : S.Nonempty := by
    rcases hGood_nonempty with ⟨β, hβ⟩
    exact ⟨β, by simpa [S] using hβ⟩
  rcases exists_lt_of_lt_csSup hS_nonempty (by simpa [S] using hs_lt) with ⟨β, hβS, hsβ⟩
  -- Pick one already verified prefix extending past `s`.
  exact hGood_prefix (by simpa [S] using hβS) ⟨hs_nonneg, hsβ.le⟩

/-- Helper for Chapter02 Theorem 2.5.9: on a short ray that stays inside the initial sublevel
set, the secant slope differs from the base directional derivative by one gradient-difference term
at an interior mean-value point. -/
private lemma shortRaySecantSlopeError_le_gradDiffNorm
    {grad : E → E}
    (h_hasGradient :
      ∀ y ∈ initialSublevelSet f (x 0), HasGradientVectorAt f (grad y) y)
    {xBase u : E}
    {β : ℝ}
    (hβ : 0 < β)
    (hsegment :
      ∀ s ∈ Set.Icc (0 : ℝ) β, xBase + s • u ∈ initialSublevelSet f (x 0)) :
    ∃ ξ ∈ Set.Ioo (0 : ℝ) β,
      |((f (xBase + β • u) - f xBase) / β) - inner ℝ (grad xBase) u| ≤
        ‖grad (xBase + ξ • u) - grad xBase‖ * ‖u‖ := by
  let φ : ℝ → ℝ := fun s ↦ f (xBase + s • u)
  have hφ_cont : ContinuousOn φ (Set.Icc (0 : ℝ) β) := by
    intro t ht
    have hGradAt : HasGradientVectorAt f (grad (xBase + t • u)) (xBase + t • u) :=
      h_hasGradient (xBase + t • u) (hsegment t ht)
    have hRay :
        DifferentiableAt ℝ (fun s : ℝ ↦ xBase + s • u) t :=
      (((hasDerivAt_id' t).smul_const u).const_add xBase).differentiableAt
    have hφ_diff : DifferentiableAt ℝ φ t := by
      dsimp [φ]
      have hfdiff : DifferentiableAt ℝ f (xBase + t • u) := hGradAt.hasFDerivAt.differentiableAt
      exact hfdiff.comp t hRay
    exact hφ_diff.continuousAt.continuousWithinAt
  have hφ_diff : DifferentiableOn ℝ φ (Set.Ioo (0 : ℝ) β) := by
    intro t ht
    have hGradAt : HasGradientVectorAt f (grad (xBase + t • u)) (xBase + t • u) :=
      h_hasGradient (xBase + t • u) (hsegment t ⟨ht.1.le, ht.2.le⟩)
    have hRay :
        DifferentiableAt ℝ (fun s : ℝ ↦ xBase + s • u) t :=
      (((hasDerivAt_id' t).smul_const u).const_add xBase).differentiableAt
    dsimp [φ]
    have hfdiff : DifferentiableAt ℝ f (xBase + t • u) := hGradAt.hasFDerivAt.differentiableAt
    exact (hfdiff.comp t hRay).differentiableWithinAt
  obtain ⟨ξ, hξ, hξeq⟩ := exists_deriv_eq_slope φ hβ hφ_cont hφ_diff
  refine ⟨ξ, hξ, ?_⟩
  have hGradAt : HasGradientVectorAt f (grad (xBase + ξ • u)) (xBase + ξ • u) :=
    h_hasGradient (xBase + ξ • u) (hsegment ξ ⟨hξ.1.le, hξ.2.le⟩)
  have hderiv :
      deriv φ ξ = inner ℝ (grad (xBase + ξ • u)) u := by
    dsimp [φ]
    have hRay : HasDerivAt (fun s : ℝ ↦ xBase + s • u) u ξ := by
      simpa [one_smul] using ((hasDerivAt_id' ξ).smul_const u).const_add xBase
    change deriv (f ∘ fun s : ℝ ↦ xBase + s • u) ξ = inner ℝ (grad (xBase + ξ • u)) u
    simpa [InnerProductSpace.toDualMap_apply_apply] using
      (hGradAt.hasFDerivAt.comp_hasDerivAt ξ hRay).deriv
  have hξeq' :
      deriv φ ξ = (f (xBase + β • u) - f xBase) / β := by
    simpa [φ] using hξeq
  have hslope :
      ((f (xBase + β • u) - f xBase) / β) - inner ℝ (grad xBase) u =
        inner ℝ (grad (xBase + ξ • u) - grad xBase) u := by
    calc
      ((f (xBase + β • u) - f xBase) / β) - inner ℝ (grad xBase) u
          = deriv φ ξ - inner ℝ (grad xBase) u := by rw [hξeq']
      _ = inner ℝ (grad (xBase + ξ • u)) u - inner ℝ (grad xBase) u := by rw [hderiv]
      _ = inner ℝ (grad (xBase + ξ • u) - grad xBase) u := by rw [inner_sub_left]
  -- The mean-value point rewrites the secant-slope error as one inner-product perturbation.
  calc
    |((f (xBase + β • u) - f xBase) / β) - inner ℝ (grad xBase) u|
        = |inner ℝ (grad (xBase + ξ • u) - grad xBase) u| := by rw [hslope]
    _ ≤ ‖grad (xBase + ξ • u) - grad xBase‖ * ‖u‖ := abs_real_inner_le_norm _ _

/-- Helper for Chapter02 Theorem 2.5.9: once the direction norms are uniformly controlled near
`xBar`, one geometric backtracking exponent makes every corresponding trial length uniformly short
on that neighborhood. -/
lemma nonmonotoneArmijo_uniformTrialLength_nearNonstationaryPoint
    {grad : E → E} {xBar : E} {αbar : ℝ}
    (h_mem : ∀ k, x k ∈ initialSublevelSet f (x 0))
    (h_iterateGradient_eq : ∀ k, g k = grad (x k))
    (hc2 : 0 < c2)
    (h_dir_bound :
      ∀ k,
        x k ∈ initialSublevelSet f (x 0) →
          ‖d k‖ ≤ c2 * ‖g k‖)
    (h_lineSearch : IsNonmonotoneArmijoLineSearch f x g d α τ σ γ M m exp)
    (h_gradUniform : UniformContinuousOn grad (initialSublevelSet f (x 0)))
    (hxBar_mem : xBar ∈ initialSublevelSet f (x 0))
    (hαbar_pos : 0 < αbar) :
    ∃ hbar : ℕ, ∃ δ > 0,
      ∀ i,
        dist (x i) xBar < δ →
          nonmonotoneArmijoStep τ σ hbar * ‖d i‖ ≤ αbar := by
  rcases
      nonmonotoneArmijo_gradientNormUpperBoundNearAccumulationPoint
        (f := f)
        (x := x)
        (grad := grad)
        h_gradUniform
        hxBar_mem with
    ⟨G, hG_pos, δ, hδ_pos, hGradUpper⟩
  let D : ℝ := c2 * G
  have hD_pos : 0 < D := by
    dsimp [D]
    positivity
  have hTarget_pos : 0 < αbar / (τ * D) := by
    exact div_pos hαbar_pos (mul_pos h_lineSearch.tau_pos hD_pos)
  obtain ⟨hbar, hpow_lt⟩ : ∃ hbar : ℕ, σ ^ hbar < αbar / (τ * D) := by
    exact exists_pow_lt_of_lt_one hTarget_pos h_lineSearch.sigma_mem_Ioo.2
  refine ⟨hbar, δ, hδ_pos, ?_⟩
  intro i hi
  have hi_mem : x i ∈ initialSublevelSet f (x 0) := h_mem i
  have hi_grad_upper : ‖grad (x i)‖ ≤ G :=
    hGradUpper (x i) hi_mem hi
  have hi_dir_bound :
      ‖d i‖ ≤ D := by
    calc
      ‖d i‖ ≤ c2 * ‖g i‖ := h_dir_bound i hi_mem
      _ = c2 * ‖grad (x i)‖ := by rw [h_iterateGradient_eq i]
      _ ≤ c2 * G := mul_le_mul_of_nonneg_left hi_grad_upper (le_of_lt hc2)
      _ = D := rfl
  have hStep_nonneg : 0 ≤ nonmonotoneArmijoStep τ σ hbar := by
    exact le_of_lt <| mul_pos (pow_pos h_lineSearch.sigma_mem_Ioo.1 _) h_lineSearch.tau_pos
  have hStepD_lt : nonmonotoneArmijoStep τ σ hbar * D < αbar := by
    have hτD_pos : 0 < τ * D := by
      exact mul_pos h_lineSearch.tau_pos hD_pos
    have hmul :
        σ ^ hbar * (τ * D) < (αbar / (τ * D)) * (τ * D) :=
      mul_lt_mul_of_pos_right hpow_lt hτD_pos
    have hstep_eq :
        nonmonotoneArmijoStep τ σ hbar * D = σ ^ hbar * (τ * D) := by
      simp [nonmonotoneArmijoStep, D, mul_assoc, mul_left_comm, mul_comm]
    have htarget_eq : (αbar / (τ * D)) * (τ * D) = αbar := by
      field_simp [h_lineSearch.tau_pos.ne', hD_pos.ne']
    rw [hstep_eq]
    calc
      σ ^ hbar * (τ * D) < (αbar / (τ * D)) * (τ * D) := hmul
      _ = αbar := htarget_eq
  -- The chosen exponent makes every nearby trial length shorter than the prescribed radius.
  exact le_of_lt <|
    lt_of_le_of_lt
      (mul_le_mul_of_nonneg_left hi_dir_bound hStep_nonneg)
      hStepD_lt

/-- Helper for Chapter02 Theorem 2.5.9: near a nonstationary accumulation point, one fixed
backtracking exponent is accepted uniformly. The proof keeps the short normalized search ray
inside the initial sublevel set up to the maximal verified prefix, then uses the secant-slope
estimate together with a uniform gradient modulus to contradict any earlier stop. -/
lemma nonmonotoneArmijo_fixedAcceptance_nearNonstationaryPoint
    {grad : E → E} {xBar : E}
    (h_compact : IsCompact (initialSublevelSet f (x 0)))
    (h_mem : ∀ k, x k ∈ initialSublevelSet f (x 0))
    (h_iterateGradient_eq : ∀ k, g k = grad (x k))
    (hc1 : 0 < c1) (hc2 : 0 < c2)
    (h_descent :
      ∀ k,
        x k ∈ initialSublevelSet f (x 0) →
          inner ℝ (g k) (d k) ≤ -c1 * ‖g k‖ ^ (2 : ℕ))
    (h_dir_bound :
      ∀ k,
        x k ∈ initialSublevelSet f (x 0) →
          ‖d k‖ ≤ c2 * ‖g k‖)
    (h_lineSearch : IsNonmonotoneArmijoLineSearch f x g d α τ σ γ M m exp)
    (h_hasGradient :
      ∀ y ∈ initialSublevelSet f (x 0), HasGradientVectorAt f (grad y) y)
    (h_gradUniform : UniformContinuousOn grad (initialSublevelSet f (x 0)))
    (hxBar_mem : xBar ∈ initialSublevelSet f (x 0))
    (hgrad_ne : grad xBar ≠ 0) :
    ∃ hbar : ℕ, ∃ δ > 0,
      ∀ i,
        dist (x i) xBar < δ →
          nonmonotoneArmijoAcceptsAtExponent f x g d τ σ γ m i hbar := by
  rcases
      nonmonotoneArmijo_gradientNormLowerBoundNearNonstationaryPoint
        (f := f)
        (x := x)
        (grad := grad)
        h_gradUniform
        hxBar_mem
        hgrad_ne with
    ⟨ε, hε_pos, δGrad, hδGrad_pos, hGradLower⟩
  have hOneSubGamma_pos : 0 < 1 - γ := by
    nlinarith [h_lineSearch.gamma_mem_Ioo.2]
  let ηGrad : ℝ := (1 - γ) * (c1 * ε / c2)
  have hηGrad_pos : 0 < ηGrad := by
    dsimp [ηGrad]
    positivity
  rcases
      uniformContinuousOn_norm_sub_le_of_dist_le
        (f := f)
        (x := x)
        h_gradUniform
        hηGrad_pos with
    ⟨αbar, hαbar_pos, hGradMod⟩
  rcases
      nonmonotoneArmijo_uniformTrialLength_nearNonstationaryPoint
        (f := f)
        (x := x)
        (g := g)
        (d := d)
        (α := α)
        (τ := τ)
        (σ := σ)
        (γ := γ)
        (c2 := c2)
        (M := M)
        (m := m)
        (exp := exp)
        (grad := grad)
        (xBar := xBar)
        (αbar := αbar)
        h_mem
        h_iterateGradient_eq
        hc2
        h_dir_bound
        h_lineSearch
        h_gradUniform
        hxBar_mem
        hαbar_pos with
    ⟨hbar, δTrial, hδTrial_pos, hTrial⟩
  refine ⟨hbar, min δGrad δTrial, ?_, ?_⟩
  · exact lt_min hδGrad_pos hδTrial_pos
  intro i hi
  have hi_mem : x i ∈ initialSublevelSet f (x 0) := h_mem i
  have hi_grad : ε ≤ ‖grad (x i)‖ := by
    exact hGradLower (x i) hi_mem (lt_of_lt_of_le hi (min_le_left _ _))
  have hi_trial :
      nonmonotoneArmijoStep τ σ hbar * ‖d i‖ ≤ αbar := by
    exact hTrial i (lt_of_lt_of_le hi (min_le_right _ _))
  have hdi_ne : d i ≠ 0 := h_lineSearch.direction_ne i
  let u : E := (‖d i‖)⁻¹ • d i
  let ray : ℝ → E := fun s ↦ x i + s • u
  have hu_norm : ‖u‖ = 1 := by
    dsimp [u]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hdi_ne))]
    field_simp [norm_ne_zero_iff.mpr hdi_ne]
  have hBaseInner :
      inner ℝ (grad (x i)) u ≤ -(c1 * ε / c2) := by
    dsimp [u]
    have hdescent_i :
        inner ℝ (grad (x i)) (d i) ≤ -c1 * ‖grad (x i)‖ ^ (2 : ℕ) := by
      simpa [h_iterateGradient_eq i] using h_descent i hi_mem
    have hdir_i :
        ‖d i‖ ≤ c2 * ‖grad (x i)‖ := by
      simpa [h_iterateGradient_eq i] using h_dir_bound i hi_mem
    have hnorm_pos : 0 < ‖d i‖ := norm_pos_iff.mpr hdi_ne
    have hgrad_nonneg : 0 ≤ ‖grad (x i)‖ := norm_nonneg _
    rw [inner_smul_right, inv_eq_one_div]
    have hnorm_control :
        ε * ‖d i‖ ≤ c2 * ‖grad (x i)‖ ^ (2 : ℕ) := by
      nlinarith [hdir_i, hi_grad, hc2, hε_pos.le, hgrad_nonneg]
    have hscaled :
        c2 * inner ℝ (grad (x i)) (d i) ≤ -(c1 * ε * ‖d i‖) := by
      nlinarith [hdescent_i, hnorm_control, hc1]
    have hinner_le :
        inner ℝ (grad (x i)) (d i) ≤ -((c1 * ε * ‖d i‖) / c2) := by
      field_simp [hc2.ne']
      simpa [mul_assoc, mul_left_comm, mul_comm] using hscaled
    have hdiv_le :
        inner ℝ (grad (x i)) (d i) / ‖d i‖ ≤ -(c1 * ε / c2) := by
      apply (div_le_iff₀ hnorm_pos).2
      simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using hinner_le
    simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using hdiv_le
  have hBaseNeg : inner ℝ (grad (x i)) u < 0 := by
    have hCoeff_pos : 0 < c1 * ε / c2 := by
      positivity
    linarith
  have hRayCont : Continuous ray := by
    dsimp [ray]
    fun_prop
  have hShortArmijo :
      ∀ {β : ℝ},
        0 < β →
        β ≤ αbar →
        (∀ s ∈ Set.Icc (0 : ℝ) β, ray s ∈ initialSublevelSet f (x 0)) →
          f (ray β) ≤ f (x i) + γ * β * inner ℝ (g i) u := by
    intro β hβ_pos hβ_le hsegment
    rcases
        shortRaySecantSlopeError_le_gradDiffNorm
          (f := f)
          (x := x)
          (h_hasGradient := h_hasGradient)
          (xBase := x i)
          (u := u)
          (β := β)
          hβ_pos
          hsegment with
      ⟨ξ, hξ, hSlopeErr⟩
    have hξ_mem : ray ξ ∈ initialSublevelSet f (x 0) := hsegment ξ ⟨hξ.1.le, hξ.2.le⟩
    have hξ_dist :
        dist (ray ξ) (x i) ≤ αbar := by
      calc
        dist (ray ξ) (x i) = ‖ξ • u‖ := by
          simp [ray, dist_eq_norm, sub_eq_add_neg, add_comm, add_left_comm]
        _ = |ξ| * ‖u‖ := norm_smul _ _
        _ = ξ := by
          rw [hu_norm, mul_one, abs_of_nonneg hξ.1.le]
        _ ≤ αbar := le_trans hξ.2.le hβ_le
    have hGradErr :
        ‖grad (ray ξ) - grad (x i)‖ ≤ ηGrad := by
      exact hGradMod hξ_mem hi_mem hξ_dist
    have hSlopeUpper :
        ((f (ray β) - f (x i)) / β) ≤ inner ℝ (grad (x i)) u + ηGrad := by
      calc
        ((f (ray β) - f (x i)) / β) ≤
            inner ℝ (grad (x i)) u +
              ‖grad (ray ξ) - grad (x i)‖ * ‖u‖ := by
          have hAbsUpper :
              |((f (ray β) - f (x i)) / β) - inner ℝ (grad (x i)) u| ≤
                ‖grad (ray ξ) - grad (x i)‖ * ‖u‖ := hSlopeErr
          exact (sub_le_iff_le_add').mp (abs_le.mp hAbsUpper).2
        _ = inner ℝ (grad (x i)) u + ‖grad (ray ξ) - grad (x i)‖ := by
          rw [hu_norm, mul_one]
        _ ≤ inner ℝ (grad (x i)) u + ηGrad := by
          simpa [add_comm, add_left_comm, add_assoc] using
            add_le_add_left hGradErr (inner ℝ (grad (x i)) u)
    have hGammaSlope :
        inner ℝ (grad (x i)) u + ηGrad ≤ γ * inner ℝ (grad (x i)) u := by
      have hBaseGap : ηGrad ≤ -(1 - γ) * inner ℝ (grad (x i)) u := by
        dsimp [ηGrad]
        nlinarith [hBaseInner]
      nlinarith
    have hSlopeGamma :
        ((f (ray β) - f (x i)) / β) ≤ γ * inner ℝ (grad (x i)) u :=
      le_trans hSlopeUpper hGammaSlope
    have hβ_nonneg : 0 ≤ β := hβ_pos.le
    have hScaled := (mul_le_mul_of_nonneg_left hSlopeGamma hβ_nonneg)
    have hBeta_ne : β ≠ 0 := ne_of_gt hβ_pos
    have hGradEq : inner ℝ (grad (x i)) u = inner ℝ (g i) u := by
      rw [h_iterateGradient_eq i]
    rw [hGradEq] at hScaled
    have hβeq :
        β * (((f (ray β) - f (x i)) / β)) = f (ray β) - f (x i) := by
      field_simp [hBeta_ne]
    rw [hβeq] at hScaled
    linarith
  have hRayStart :
      ∃ β0 > 0,
        β0 ∈ Set.Icc (0 : ℝ) αbar ∧
          ∀ s ∈ Set.Icc (0 : ℝ) β0, ray s ∈ initialSublevelSet f (x 0) := by
    have hGradAtBase : HasGradientVectorAt f (grad (x i)) (x i) := by
      simpa using h_hasGradient (x i) hi_mem
    have hRayDeriv0 : HasDerivAt (fun s : ℝ ↦ x i + s • u) u 0 := by
      simpa [one_smul] using ((hasDerivAt_id' (x := (0 : ℝ))).smul_const u).const_add (x i)
    have hSliceDeriv :
        HasDerivAt (fun s : ℝ ↦ f (ray s) - f (x i)) (inner ℝ (grad (x i)) u) 0 := by
      have hGradAtBase0 : HasGradientVectorAt f (grad (x i)) (ray 0) := by
        simpa [ray] using hGradAtBase
      have hComp :
          HasDerivAt ((fun y : E ↦ f y) ∘ fun s : ℝ ↦ x i + s • u)
            (inner ℝ (grad (x i)) u) 0 := by
        simpa [InnerProductSpace.toDualMap_apply_apply] using
          (hGradAtBase0.hasFDerivAt.comp_hasDerivAt 0 hRayDeriv0)
      simpa [ray] using hComp.sub_const (f (x i))
    rcases
        exists_posInterval_lt_zero_of_hasDerivAt_neg_zero
          hSliceDeriv
          hBaseNeg
          (by simp [ray]) with
      ⟨δStart, hδStart_pos, hδStart⟩
    let β0 : ℝ := min (δStart / 2) αbar
    have hβ0_pos : 0 < β0 := by
      dsimp [β0]
      positivity
    have hβ0_nonneg : 0 ≤ β0 := by
      positivity
    refine ⟨β0, hβ0_pos, ⟨⟨hβ0_nonneg, min_le_right _ _⟩, ?_⟩⟩
    intro s hs
    rcases eq_or_lt_of_le hs.1 with rfl | hs_pos
    · simpa [ray] using hi_mem
    · have hs_lt : s < δStart := by
        have hs_le_half : s ≤ δStart / 2 := by
          dsimp [β0] at hs
          exact le_trans hs.2 (min_le_left _ _)
        linarith
      have hDrop0 : f (ray s) - f (x i) < 0 := hδStart s hs_pos hs_lt
      have hDrop : f (ray s) < f (x i) := by
        linarith
      exact by
        change f (ray s) ≤ f (x 0)
        have hi_val : f (x i) ≤ f (x 0) := hi_mem
        linarith
  let Good : ℝ → Prop :=
    fun β ↦ β ∈ Set.Icc (0 : ℝ) αbar ∧
      ∀ s ∈ Set.Icc (0 : ℝ) β, ray s ∈ initialSublevelSet f (x 0)
  rcases hRayStart with ⟨β0, hβ0_pos, hGood0⟩
  have hGood_nonempty : ∃ β : ℝ, Good β := ⟨β0, hGood0⟩
  have hGoodSet_nonempty : ({β : ℝ | Good β} : Set ℝ).Nonempty := by
    exact ⟨β0, hGood0⟩
  have hGood_bdd : BddAbove {β : ℝ | Good β} := by
    refine ⟨αbar, ?_⟩
    intro β hβ
    exact hβ.1.2
  let t : ℝ := sSup {β : ℝ | Good β}
  have ht_le : t ≤ αbar := by
    exact csSup_le hGoodSet_nonempty fun β hβ ↦ hβ.1.2
  have ht_pos : 0 < t := by
    have hβ0_le : β0 ≤ t := by
      exact le_csSup hGood_bdd hGood0
    exact lt_of_lt_of_le hβ0_pos hβ0_le
  have hPrefix :
      ∀ s ∈ Set.Icc (0 : ℝ) t, s < t → ray s ∈ initialSublevelSet f (x 0) := by
    intro s hs hs_lt
    exact
      goodPrefixMemOfLtCsSup
        (f := f)
        (x := x)
        (ray := ray)
        (Good := Good)
        hGood_nonempty
        (fun {_ s} hβ hsβ ↦ hβ.2 s hsβ)
        hs.1
        (by simpa [Good, t] using hs_lt)
  have hRayT_mem : ray t ∈ initialSublevelSet f (x 0) := by
    exact
      closedRayEndpointMemOfLeftPrefix
        (C := initialSublevelSet f (x 0))
        (ray := ray)
        (τ := t)
        h_compact.isClosed
        ht_pos
        hRayCont
        hPrefix
  have hSegment_t :
      ∀ s ∈ Set.Icc (0 : ℝ) t, ray s ∈ initialSublevelSet f (x 0) := by
    intro s hs
    rcases lt_or_eq_of_le hs.2 with hs_lt | rfl
    · exact hPrefix s hs hs_lt
    · exact hRayT_mem
  have ht_eq : t = αbar := by
    apply le_antisymm ht_le
    by_contra ht_lt
    have ht_lt' : t < αbar := lt_of_not_ge ht_lt
    have hAtT :
        f (ray t) ≤ f (x i) + γ * t * inner ℝ (g i) u := by
      exact hShortArmijo ht_pos ht_le hSegment_t
    have hAtT_lt : f (ray t) < f (x i) := by
      have hCoeff_pos : 0 < γ * t := by
        exact mul_pos h_lineSearch.gamma_mem_Ioo.1 ht_pos
      have hgradNeg : inner ℝ (g i) u < 0 := by
        rw [h_iterateGradient_eq i]
        exact hBaseNeg
      have hnegTerm : γ * t * inner ℝ (g i) u < 0 := by
        exact mul_neg_of_pos_of_neg hCoeff_pos hgradNeg
      linarith
    have hGap : 0 < f (x 0) - f (ray t) := by
      have hi_val : f (x i) ≤ f (x 0) := hi_mem
      linarith
    have hContAtT : ContinuousAt (fun s : ℝ ↦ f (ray s)) t := by
      have hGradAtT : HasGradientVectorAt f (grad (ray t)) (ray t) :=
        h_hasGradient (ray t) hRayT_mem
      exact hGradAtT.differentiableAt.continuousAt.comp hRayCont.continuousAt
    rcases (Metric.continuousAt_iff.mp hContAtT) (f (x 0) - f (ray t)) hGap with
      ⟨δCont, hδCont_pos, hδCont⟩
    let ρ : ℝ := min ((αbar - t) / 2) (δCont / 2)
    have hρ_pos : 0 < ρ := by
      dsimp [ρ]
      positivity
    let β1 : ℝ := t + ρ
    have hβ1_gt : t < β1 := by
      dsimp [β1]
      linarith
    have hβ1_mem : β1 ∈ Set.Icc (0 : ℝ) αbar := by
      constructor
      · dsimp [β1]
        linarith
      · dsimp [β1, ρ]
        have hρ_le : ρ ≤ (αbar - t) / 2 := min_le_left _ _
        linarith
    have hβ1_close : dist β1 t < δCont := by
      have hβ1_sub : β1 - t = ρ := by
        dsimp [β1, ρ]
        ring
      have hρ_lt : ρ < δCont := by
        dsimp [ρ]
        have : ρ ≤ δCont / 2 := min_le_right _ _
        linarith
      simpa [Real.dist_eq, hβ1_sub, abs_of_nonneg hρ_pos.le] using hρ_lt
    have hGood1 : Good β1 := by
      constructor
      · exact hβ1_mem
      intro s hs
      rcases lt_or_ge s t with hs_lt | hs_ge
      · exact hPrefix s ⟨hs.1, hs_lt.le⟩ hs_lt
      · have hs_dist : dist s t < δCont := by
          have hs_sub : s - t < δCont := by
            have hs_le : s ≤ β1 := hs.2
            have : s - t ≤ β1 - t := sub_le_sub_right hs_le t
            have hβ1_sub : β1 - t = ρ := by
              dsimp [β1, ρ]
              ring
            rw [hβ1_sub] at this
            have hρ_lt : ρ < δCont := by
              dsimp [ρ]
              have : ρ ≤ δCont / 2 := min_le_right _ _
              linarith
            linarith
          simpa [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hs_ge)] using hs_sub
        have hCloseVal : dist (f (ray s)) (f (ray t)) < f (x 0) - f (ray t) :=
          hδCont hs_dist
        have hCloseAbs : |f (ray s) - f (ray t)| < f (x 0) - f (ray t) := by
          simpa [Real.dist_eq] using hCloseVal
        have hUpper : f (ray s) - f (ray t) < f (x 0) - f (ray t) := (abs_lt.mp hCloseAbs).2
        change f (ray s) ≤ f (x 0)
        linarith
    have hβ1_le : β1 ≤ t := le_csSup hGood_bdd hGood1
    exact (not_lt_of_ge hβ1_le) hβ1_gt
  have hSegment_alpha :
      ∀ s ∈ Set.Icc (0 : ℝ) αbar, ray s ∈ initialSublevelSet f (x 0) := by
    simpa [t, ht_eq, Good] using hSegment_t
  let β : ℝ := nonmonotoneArmijoStep τ σ hbar * ‖d i‖
  have hβ_pos : 0 < β := by
    dsimp [β]
    exact mul_pos
      (mul_pos (pow_pos h_lineSearch.sigma_mem_Ioo.1 _) h_lineSearch.tau_pos)
      (norm_pos_iff.mpr hdi_ne)
  have hβ_le : β ≤ αbar := by
    simpa [β] using hi_trial
  have hAcceptCurrent :
      f (ray β) ≤ f (x i) + γ * β * inner ℝ (g i) u := by
    exact hShortArmijo hβ_pos hβ_le (fun s hs ↦ hSegment_alpha s ⟨hs.1, le_trans hs.2 hβ_le⟩)
  have hRef :
      f (x i) ≤ nonmonotoneArmijoReferenceValue f x i (m i) := by
    rw [nonmonotoneArmijoReferenceValue_eq]
    exact
      Finset.le_sup'
        (s := nonmonotoneArmijoWindow i (m i))
        (f := fun j ↦ f (x (i - j)))
        (by exact mem_nonmonotoneArmijoWindow.mpr ⟨Nat.zero_le i, Nat.zero_le (m i)⟩)
  have hStepPoint :
      ray β = x i + nonmonotoneArmijoStep τ σ hbar • d i := by
    dsimp [ray, β, u]
    congr 1
    rw [smul_smul]
    have hscalar : (nonmonotoneArmijoStep τ σ hbar * ‖d i‖) * ‖d i‖⁻¹ =
        nonmonotoneArmijoStep τ σ hbar := by
      field_simp [norm_ne_zero_iff.mpr hdi_ne]
    rw [hscalar]
  have hBetaInner :
      γ * β * inner ℝ (g i) u =
        γ * nonmonotoneArmijoStep τ σ hbar * inner ℝ (g i) (d i) := by
    dsimp [β, u]
    rw [inner_smul_right]
    have hscalar : ‖d i‖ * ‖d i‖⁻¹ = (1 : ℝ) := by
      field_simp [norm_ne_zero_iff.mpr hdi_ne]
    calc
      γ * (nonmonotoneArmijoStep τ σ hbar * ‖d i‖) * (‖d i‖⁻¹ * inner ℝ (g i) (d i))
          = γ * nonmonotoneArmijoStep τ σ hbar * (‖d i‖ * ‖d i‖⁻¹) *
              inner ℝ (g i) (d i) := by ring
      _ = γ * nonmonotoneArmijoStep τ σ hbar * inner ℝ (g i) (d i) := by
        rw [hscalar]
        ring
  -- The fixed geometric trial length is accepted once the whole short normalized ray stays in
  -- the sublevel set and the short-ray Armijo estimate is rewritten back to the original scale.
  rw [nonmonotoneArmijoAcceptsAtExponent_iff]
  rw [← hStepPoint]
  calc
    f (ray β) ≤ f (x i) + γ * β * inner ℝ (g i) u := hAcceptCurrent
    _ ≤ nonmonotoneArmijoReferenceValue f x i (m i) +
          γ * β * inner ℝ (g i) u := by
      linarith
    _ = nonmonotoneArmijoReferenceValue f x i (m i) +
          γ * nonmonotoneArmijoStep τ σ hbar * inner ℝ (g i) (d i) := by
      rw [hBetaInner]

/-- Helper for Chapter02 Theorem 2.5.9: once one knows that the accepted exponent is at most a
fixed `hbar`, the actual steplength is bounded below by the corresponding geometric trial
steplength. -/
lemma nonmonotoneArmijo_alphaLowerBound_of_exponentBound
    {k hbar : ℕ}
    (h_lineSearch : IsNonmonotoneArmijoLineSearch f x g d α τ σ γ M m exp)
    (hk : exp k ≤ hbar) :
    τ * σ ^ hbar ≤ α k := by
  -- The geometric trial sequence is antitone because `σ ∈ (0, 1)`.
  have hpow : σ ^ hbar ≤ σ ^ exp k := by
    by_cases hEq : hbar = exp k
    · simp [hEq]
    · exact le_of_lt <|
        (pow_right_strictAnti₀ h_lineSearch.sigma_mem_Ioo.1 h_lineSearch.sigma_mem_Ioo.2)
          (lt_of_le_of_ne hk (by simpa [eq_comm] using hEq))
  have hτ_nonneg : 0 ≤ τ := le_of_lt h_lineSearch.tau_pos
  calc
    τ * σ ^ hbar ≤ τ * σ ^ exp k := by
      exact mul_le_mul_of_nonneg_left hpow hτ_nonneg
    _ = α k := by
      simpa [nonmonotoneArmijoStep, mul_comm, mul_left_comm, mul_assoc] using
        (h_lineSearch.alpha_eq k).symm

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
/-- Helper for Chapter02 Theorem 2.5.9: the current iterate value is one entry in the bounded
memory window, so the nonmonotone Armijo reference value always dominates `f (x k)`. -/
lemma nonmonotoneArmijo_currentValue_le_referenceValue
    (k : ℕ) :
    f (x k) ≤ nonmonotoneArmijoReferenceValue f x k (m k) := by
  -- The index `0` belongs to every window, so the reference supremum dominates the current value.
  rw [nonmonotoneArmijoReferenceValue_eq]
  exact Finset.le_sup' (s := nonmonotoneArmijoWindow k (m k)) (f := fun j ↦ f (x (k - j)))
    (by exact mem_nonmonotoneArmijoWindow.mpr ⟨Nat.zero_le k, Nat.zero_le (m k)⟩)

/-- Helper for Chapter02 Theorem 2.5.9: once the gradient norm at `x i` is uniformly bounded
away from `0`, uniform continuity of `grad` keeps every nearby normalized directional derivative
strictly negative with a fixed margin. -/
lemma nonmonotoneArmijo_normalizedDirectionInnerUpperBound
    {grad : E → E} {i : ℕ} {ε αbar : ℝ} {y : E}
    (h_mem : ∀ k, x k ∈ initialSublevelSet f (x 0))
    (h_iterateGradient_eq : ∀ k, g k = grad (x k))
    (hc1 : 0 < c1) (hc2 : 0 < c2)
    (h_descent :
      ∀ k,
        x k ∈ initialSublevelSet f (x 0) →
          inner ℝ (g k) (d k) ≤ -c1 * ‖g k‖ ^ (2 : ℕ))
    (h_dir_bound :
      ∀ k,
        x k ∈ initialSublevelSet f (x 0) →
          ‖d k‖ ≤ c2 * ‖g k‖)
    (h_lineSearch : IsNonmonotoneArmijoLineSearch f x g d α τ σ γ M m exp)
    (h_mod :
      ∀ {z w : E},
        z ∈ initialSublevelSet f (x 0) →
        w ∈ initialSublevelSet f (x 0) →
        dist z w ≤ αbar →
        ‖grad z - grad w‖ ≤ (c1 * ε) / (2 * c2))
    (hε_nonneg : 0 ≤ ε)
    (hε : ε ≤ ‖grad (x i)‖)
    (hy : y ∈ initialSublevelSet f (x 0))
    (hy_dist : dist y (x i) ≤ αbar) :
    inner ℝ (grad y) ((‖d i‖)⁻¹ • d i) ≤ -(c1 * ε / (2 * c2)) := by
  have hi_mem : x i ∈ initialSublevelSet f (x 0) := h_mem i
  have hdi_ne : d i ≠ 0 := h_lineSearch.direction_ne i
  have hu_norm : ‖((‖d i‖)⁻¹ • d i)‖ = 1 := by
    -- Normalizing the nonzero search direction gives a unit vector.
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hdi_ne))]
    field_simp [norm_ne_zero_iff.mpr hdi_ne]
  have hbase :
      inner ℝ (grad (x i)) ((‖d i‖)⁻¹ • d i) ≤ -(c1 * ε / c2) := by
    have hdescent_i :
        inner ℝ (grad (x i)) (d i) ≤ -c1 * ‖grad (x i)‖ ^ (2 : ℕ) := by
      simpa [h_iterateGradient_eq i] using h_descent i hi_mem
    have hdir_i :
        ‖d i‖ ≤ c2 * ‖grad (x i)‖ := by
      simpa [h_iterateGradient_eq i] using h_dir_bound i hi_mem
    have hnorm_pos : 0 < ‖d i‖ := norm_pos_iff.mpr hdi_ne
    have hgrad_nonneg : 0 ≤ ‖grad (x i)‖ := norm_nonneg _
    -- Rewrite the normalized derivative back to the original direction and divide the descent
    -- inequality by the direction norm.
    rw [inner_smul_right, inv_eq_one_div]
    have hnorm_control :
        ε * ‖d i‖ ≤ c2 * ‖grad (x i)‖ ^ (2 : ℕ) := by
      nlinarith [hdir_i, hε, hc2, hε_nonneg, hgrad_nonneg]
    have hscaled :
        c2 * inner ℝ (grad (x i)) (d i) ≤ -(c1 * ε * ‖d i‖) := by
      nlinarith [hdescent_i, hnorm_control, hc1]
    have hinner_le :
        inner ℝ (grad (x i)) (d i) ≤ -((c1 * ε * ‖d i‖) / c2) := by
      field_simp [hc2.ne']
      simpa [mul_assoc, mul_left_comm, mul_comm] using hscaled
    have hdiv_le :
        inner ℝ (grad (x i)) (d i) / ‖d i‖ ≤ -(c1 * ε / c2) := by
      apply (div_le_iff₀ hnorm_pos).2
      simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using hinner_le
    simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using hdiv_le
  have hclose :
      ‖grad y - grad (x i)‖ ≤ (c1 * ε) / (2 * c2) := by
    -- The prescribed modulus bounds the gradient oscillation between `y` and the base iterate.
    exact h_mod hy hi_mem (by simpa [dist_comm] using hy_dist)
  have hperturb :
      inner ℝ (grad y - grad (x i)) ((‖d i‖)⁻¹ • d i) ≤ (c1 * ε) / (2 * c2) := by
    -- The unit normalization turns the inner-product perturbation into a pure gradient-difference
    -- norm estimate.
    calc
      inner ℝ (grad y - grad (x i)) ((‖d i‖)⁻¹ • d i) ≤
          |inner ℝ (grad y - grad (x i)) ((‖d i‖)⁻¹ • d i)| := by
        exact le_abs_self _
      _ ≤ ‖grad y - grad (x i)‖ * ‖((‖d i‖)⁻¹ • d i)‖ := abs_real_inner_le_norm _ _
      _ = ‖grad y - grad (x i)‖ := by rw [hu_norm, mul_one]
      _ ≤ (c1 * ε) / (2 * c2) := hclose
  -- Combine the base directional-derivative bound with the perturbation estimate at `y`.
  have hsplit :
      inner ℝ (grad y) ((‖d i‖)⁻¹ • d i) =
        inner ℝ (grad (x i)) ((‖d i‖)⁻¹ • d i) +
          inner ℝ (grad y - grad (x i)) ((‖d i‖)⁻¹ • d i) := by
    rw [← sub_eq_iff_eq_add', inner_sub_left]
  calc
    inner ℝ (grad y) ((‖d i‖)⁻¹ • d i) =
        inner ℝ (grad (x i)) ((‖d i‖)⁻¹ • d i) +
          inner ℝ (grad y - grad (x i)) ((‖d i‖)⁻¹ • d i) := hsplit
    _ ≤ -(c1 * ε / c2) + (c1 * ε) / (2 * c2) := add_le_add hbase hperturb
    _ = -(c1 * ε / (2 * c2)) := by ring

/-- Helper for Chapter02 Theorem 2.5.9: an accepted-exponent bound near a nonstationary point
turns the descent inequality into a uniform positive lower bound for the Armijo correction term. -/
lemma nonmonotoneArmijo_correctionLowerBound_of_exponentBound
    {grad : E → E} {k hbar : ℕ} {ε : ℝ}
    (hc1 : 0 < c1)
    (h_descent :
      ∀ i,
        x i ∈ initialSublevelSet f (x 0) →
          inner ℝ (g i) (d i) ≤ -c1 * ‖g i‖ ^ (2 : ℕ))
    (h_lineSearch : IsNonmonotoneArmijoLineSearch f x g d α τ σ γ M m exp)
    (hk_mem : x k ∈ initialSublevelSet f (x 0))
    (hk_grad : g k = grad (x k))
    (hε_nonneg : 0 ≤ ε)
    (hε : ε ≤ ‖grad (x k)‖)
    (hk_exp : exp k ≤ hbar) :
    (τ * σ ^ hbar) * (c1 * ε ^ (2 : ℕ)) ≤
      α k * (- inner ℝ (g k) (d k)) := by
  -- First lower-bound the actual steplength by the fixed trial steplength.
  have hAlphaLower :
      τ * σ ^ hbar ≤ α k :=
    nonmonotoneArmijo_alphaLowerBound_of_exponentBound
      (f := f) (x := x) (g := g) (d := d) (α := α) (τ := τ) (σ := σ) (γ := γ)
      (M := M) (m := m) (exp := exp) (k := k) (hbar := hbar) h_lineSearch hk_exp
  have hAlpha_nonneg : 0 ≤ α k := by
    rw [h_lineSearch.alpha_eq k, nonmonotoneArmijoStep]
    exact le_of_lt <| mul_pos (pow_pos h_lineSearch.sigma_mem_Ioo.1 _) h_lineSearch.tau_pos
  -- Then turn the descent inequality and the local gradient lower bound into a correction bound.
  have hNormSq : ε ^ (2 : ℕ) ≤ ‖g k‖ ^ (2 : ℕ) := by
    rw [hk_grad]
    nlinarith [hε, hε_nonneg, norm_nonneg (grad (x k))]
  have hDescentSq : c1 * ε ^ (2 : ℕ) ≤ - inner ℝ (g k) (d k) := by
    nlinarith [h_descent k hk_mem, hc1, hNormSq]
  have hCoeff_nonneg : 0 ≤ c1 * ε ^ (2 : ℕ) := by
    positivity
  have hStep_part :
      (τ * σ ^ hbar) * (c1 * ε ^ (2 : ℕ)) ≤ α k * (c1 * ε ^ (2 : ℕ)) := by
    exact mul_le_mul_of_nonneg_right hAlphaLower hCoeff_nonneg
  have hCorr_part :
      α k * (c1 * ε ^ (2 : ℕ)) ≤ α k * (- inner ℝ (g k) (d k)) := by
    exact mul_le_mul_of_nonneg_left hDescentSq hAlpha_nonneg
  exact le_trans hStep_part hCorr_part

/-- Helper for Chapter02 Theorem 2.5.9: once the accepted exponents stay uniformly bounded on a
small neighborhood of a nonstationary cluster point, the Armijo correction term has a uniform
positive lower bound on that neighborhood. -/
lemma nonmonotoneArmijo_localCorrectionLowerBound_of_localExponentBound
    {grad : E → E} {xBar : E}
    (h_mem : ∀ k, x k ∈ initialSublevelSet f (x 0))
    (h_iterateGradient_eq : ∀ k, g k = grad (x k))
    (hc1 : 0 < c1)
    (h_descent :
      ∀ k,
        x k ∈ initialSublevelSet f (x 0) →
          inner ℝ (g k) (d k) ≤ -c1 * ‖g k‖ ^ (2 : ℕ))
    (h_lineSearch : IsNonmonotoneArmijoLineSearch f x g d α τ σ γ M m exp)
    (h_gradUniform : UniformContinuousOn grad (initialSublevelSet f (x 0)))
    (hxBar_mem : xBar ∈ initialSublevelSet f (x 0))
    (hgrad_ne : grad xBar ≠ 0)
    (h_expBound :
      ∃ hbar : ℕ, ∃ δ > 0, ∀ i, dist (x i) xBar < δ → exp i ≤ hbar) :
    ∃ η > 0, ∃ δ > 0,
      ∀ i,
        dist (x i) xBar < δ →
          η ≤ α i * (- inner ℝ (g i) (d i)) := by
  rcases
      nonmonotoneArmijo_gradientNormLowerBoundNearNonstationaryPoint
        (f := f) (x := x) (grad := grad) h_gradUniform hxBar_mem hgrad_ne with
    ⟨ε, hε_pos, δGrad, hδGrad_pos, hGradLower⟩
  rcases h_expBound with ⟨hbar, δExp, hδExp_pos, hExpBound⟩
  let δ : ℝ := min δGrad δExp
  let η : ℝ := (τ * σ ^ hbar) * (c1 * ε ^ (2 : ℕ))
  have hηPos : 0 < η := by
    dsimp [η]
    have hStepPos : 0 < τ * σ ^ hbar := by
      exact mul_pos h_lineSearch.tau_pos (pow_pos h_lineSearch.sigma_mem_Ioo.1 _)
    have hCoeffPos : 0 < c1 * ε ^ (2 : ℕ) := by
      exact mul_pos hc1 (pow_pos hε_pos _)
    exact mul_pos hStepPos hCoeffPos
  have hδPos : 0 < δ := by
    dsimp [δ]
    positivity
  refine ⟨η, hηPos, δ, hδPos, ?_⟩
  intro i hi
  have hi_mem : x i ∈ initialSublevelSet f (x 0) := h_mem i
  have hi_grad :
      ε ≤ ‖grad (x i)‖ :=
    hGradLower (x i) hi_mem (lt_of_lt_of_le hi (by exact min_le_left _ _))
  have hi_exp : exp i ≤ hbar :=
    hExpBound i (lt_of_lt_of_le hi (by exact min_le_right _ _))
  -- Apply the generic exponent-to-correction bridge on the nearby iterate.
  simpa [η] using
    nonmonotoneArmijo_correctionLowerBound_of_exponentBound
      (f := f)
      (x := x)
      (g := g)
      (d := d)
      (α := α)
      (τ := τ)
      (σ := σ)
      (γ := γ)
      (c1 := c1)
      (M := M)
      (m := m)
      (exp := exp)
      (grad := grad)
      (k := i)
      (hbar := hbar)
      (ε := ε)
      hc1
      h_descent
      h_lineSearch
      hi_mem
      (h_iterateGradient_eq i)
      hε_pos.le
      hi_grad
      hi_exp

/-- Helper for Chapter02 Theorem 2.5.9: a single fixed accepted backtracking exponent on a
neighborhood of `xBar` immediately upgrades to the least-accepted-exponent bound needed by the
correction lower-bound lemma. -/
lemma nonmonotoneArmijo_localExponentBound_of_fixedAcceptance
    {xBar : E}
    (h_lineSearch : IsNonmonotoneArmijoLineSearch f x g d α τ σ γ M m exp)
    (h_accepts :
      ∃ hbar : ℕ, ∃ δ > 0,
        ∀ i,
          dist (x i) xBar < δ →
            nonmonotoneArmijoAcceptsAtExponent f x g d τ σ γ m i hbar) :
    ∃ hbar : ℕ, ∃ δ > 0,
      ∀ i, dist (x i) xBar < δ → exp i ≤ hbar := by
  rcases h_accepts with ⟨hbar, δ, hδ_pos, hAccepts⟩
  refine ⟨hbar, δ, hδ_pos, ?_⟩
  intro i hi
  -- The canonical least-index API turns the fixed accepted trial into the desired exponent bound.
  exact h_lineSearch.le_of_acceptsAtExponent (hAccepts i hi)

/-- Helper for Chapter02 Theorem 2.5.9: once a fixed accepted exponent is available near a
nonstationary cluster point, the existing exponent-bound API immediately yields the local positive
Armijo-correction lower bound needed later in the contradiction. -/
lemma nonmonotoneArmijo_localCorrectionLowerBound_of_fixedAcceptance
    {grad : E → E} {xBar : E}
    (h_mem : ∀ k, x k ∈ initialSublevelSet f (x 0))
    (h_iterateGradient_eq : ∀ k, g k = grad (x k))
    (hc1 : 0 < c1)
    (h_descent :
      ∀ k,
        x k ∈ initialSublevelSet f (x 0) →
          inner ℝ (g k) (d k) ≤ -c1 * ‖g k‖ ^ (2 : ℕ))
    (h_lineSearch : IsNonmonotoneArmijoLineSearch f x g d α τ σ γ M m exp)
    (h_gradUniform : UniformContinuousOn grad (initialSublevelSet f (x 0)))
    (hxBar_mem : xBar ∈ initialSublevelSet f (x 0))
    (hgrad_ne : grad xBar ≠ 0)
    (h_accepts :
      ∃ hbar : ℕ, ∃ δ > 0,
        ∀ i,
          dist (x i) xBar < δ →
            nonmonotoneArmijoAcceptsAtExponent f x g d τ σ γ m i hbar) :
    ∃ η > 0, ∃ δ > 0,
      ∀ i,
        dist (x i) xBar < δ →
          η ≤ α i * (- inner ℝ (g i) (d i)) := by
  -- First convert the fixed accepted exponent into the least-accepted exponent bound.
  have hExpBound :
      ∃ hbar : ℕ, ∃ δ > 0,
        ∀ i, dist (x i) xBar < δ → exp i ≤ hbar :=
    nonmonotoneArmijo_localExponentBound_of_fixedAcceptance
      (f := f)
      (x := x)
      (g := g)
      (d := d)
      (α := α)
      (τ := τ)
      (σ := σ)
      (γ := γ)
      (M := M)
      (m := m)
      (exp := exp)
      (xBar := xBar)
      h_lineSearch
      h_accepts
  -- Then apply the already proved exponent-to-correction bridge near `xBar`.
  exact
    nonmonotoneArmijo_localCorrectionLowerBound_of_localExponentBound
      (f := f)
      (x := x)
      (g := g)
      (d := d)
      (α := α)
      (τ := τ)
      (σ := σ)
      (γ := γ)
      (c1 := c1)
      (M := M)
      (m := m)
      (exp := exp)
      (grad := grad)
      (xBar := xBar)
      h_mem
      h_iterateGradient_eq
      hc1
      h_descent
      h_lineSearch
      h_gradUniform
      hxBar_mem
      hgrad_ne
      hExpBound

omit [InnerProductSpace ℝ E] in
/-- Helper for Chapter02 Theorem 2.5.9: compactness lets one pass to a single strict-mono
subsequence along which every exact shift in the finite memory block has a convergent branch.
The unshifted branch still converges to the original cluster point `xBar`. -/
lemma nonmonotoneArmijo_exactShiftCluster_hasCommonConvergentSubseq
    {xBar : E} {φ : ℕ → ℕ} {J : ℕ}
    (h_compact : IsCompact (initialSublevelSet f (x 0)))
    (h_mem : ∀ k, x k ∈ initialSublevelSet f (x 0))
    (h_tendsto : Tendsto (x ∘ φ) atTop (nhds xBar)) :
    ∃ ν : ℕ → ℕ,
      StrictMono ν ∧
        Tendsto (fun n ↦ x (φ (ν n))) atTop (nhds xBar) ∧
          ∀ j, j ≤ J → ∃ yj, Tendsto (fun n ↦ x (φ (ν n) + j)) atTop (nhds yj) := by
  let P : ℕ → Prop :=
    fun J ↦
      ∃ ν : ℕ → ℕ,
        StrictMono ν ∧
          Tendsto (fun n ↦ x (φ (ν n))) atTop (nhds xBar) ∧
            ∀ j, j ≤ J → ∃ yj, Tendsto (fun n ↦ x (φ (ν n) + j)) atTop (nhds yj)
  have hP : ∀ J, P J := by
    intro J
    induction J with
    | zero =>
        refine ⟨id, strictMono_id, ?_, ?_⟩
        · -- The base branch is the original cluster subsequence.
          change Tendsto (x ∘ φ) atTop (nhds xBar)
          exact h_tendsto
        · intro j hj
          have hj0 : j = 0 := Nat.eq_zero_of_le_zero hj
          subst hj0
          -- Shift `0` uses the same limit `xBar`.
          refine ⟨xBar, ?_⟩
          change Tendsto (x ∘ φ) atTop (nhds xBar)
          exact h_tendsto
    | succ J ih =>
        rcases ih with ⟨ν, hν, hBase, hShift⟩
        let u : ℕ → E := fun n ↦ x (φ (ν n) + (J + 1))
        have hu_mem : ∀ n, u n ∈ initialSublevelSet f (x 0) := by
          intro n
          exact h_mem (φ (ν n) + (J + 1))
        rcases h_compact.tendsto_subseq hu_mem with ⟨y, -, μ, hμ, hμ_tendsto⟩
        refine ⟨ν ∘ μ, ?_, ?_, ?_⟩
        · intro a b hab
          exact hν (hμ hab)
        · -- Composing with the extracted subsequence preserves the `xBar` limit on shift `0`.
          change Tendsto ((fun n ↦ x (φ (ν n))) ∘ μ) atTop (nhds xBar)
          exact hBase.comp hμ.tendsto_atTop
        · intro j hj
          rcases Nat.eq_or_lt_of_le hj with rfl | hjlt
          · -- The new shift `J + 1` is precisely the sequence extracted from compactness.
            refine ⟨y, ?_⟩
            change Tendsto (u ∘ μ) atTop (nhds y)
            exact hμ_tendsto
          · rcases hShift j (Nat.le_of_lt_succ hjlt) with ⟨yj, hyj⟩
            refine ⟨yj, ?_⟩
            -- Earlier shifts keep their limits after composing with the new subsequence.
            change Tendsto ((fun n ↦ x (φ (ν n) + j)) ∘ μ) atTop (nhds yj)
            exact hyj.comp hμ.tendsto_atTop
  exact hP J

omit [InnerProductSpace ℝ E] in
/-- Helper for Chapter02 Theorem 2.5.9: composing the shifted-selector-gap package with a
strict-mono extracted subsequence preserves the same bounded-lag window and the vanishing
adjacent-gap limit on the extracted branch. -/
lemma nonmonotoneArmijo_shiftedSelectorGapAlongSubseq
    {φ ν : ℕ → ℕ}
    (h_shiftedSelectorGap :
      ∀ j : ℕ,
        ∃ θj : ℕ → ℕ,
          (∀ n, φ n + j ≤ θj n ∧ θj n ≤ φ n + j + M) ∧
            Tendsto (fun n ↦ dist (x (θj n + 1)) (x (θj n))) atTop (nhds 0))
    (hν : StrictMono ν) :
    ∀ j : ℕ,
      ∃ θj : ℕ → ℕ,
        (∀ n, φ (ν n) + j ≤ θj n ∧ θj n ≤ φ (ν n) + j + M) ∧
          Tendsto (fun n ↦ dist (x (θj n + 1)) (x (θj n))) atTop (nhds 0) := by
  intro j
  rcases h_shiftedSelectorGap j with ⟨θj, hθj_bounds, hθj_gap⟩
  use θj ∘ ν
  constructor
  · intro n
    simpa [Function.comp] using hθj_bounds (ν n)
  · -- Composing with the extracted subsequence keeps the same zero-gap limit.
    have hGapComp :
        Tendsto
          ((fun n ↦ dist (x (θj n + 1)) (x (θj n))) ∘ ν)
          atTop
          (nhds 0) :=
      hθj_gap.comp hν.tendsto_atTop
    have hGapEq :
        (fun n ↦ dist (x ((θj ∘ ν) n + 1)) (x ((θj ∘ ν) n))) =
          ((fun n ↦ dist (x (θj n + 1)) (x (θj n))) ∘ ν) := by
        funext n
        simp [Function.comp]
    exact hGapEq.symm ▸ hGapComp

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
/-- Helper for Chapter02 Theorem 2.5.9: shifting the bounded-memory reference-value sequence by a
fixed offset and composing with a cluster subsequence preserves the same limit. -/
lemma nonmonotoneArmijo_referenceShiftedTendstoAlongCluster
    {cInf : ℝ} {φ : ℕ → ℕ}
    (h_reference_tendsto :
      Tendsto (fun k ↦ nonmonotoneArmijoReferenceValue f x k (m k)) atTop (nhds cInf))
    (hφ : StrictMono φ) (j : ℕ) :
    Tendsto
      (fun n ↦ nonmonotoneArmijoReferenceValue f x (φ n + j) (m (φ n + j)))
      atTop (nhds cInf) := by
  have h_shift :
      Tendsto
        (fun k ↦ nonmonotoneArmijoReferenceValue f x (k + j) (m (k + j)))
        atTop (nhds cInf) := by
    -- First shift the whole reference sequence by the fixed offset `j`.
    exact (Filter.tendsto_add_atTop_iff_nat j).2 h_reference_tendsto
  -- Then compose the shifted sequence with the strictly monotone cluster selector `φ`.
  exact h_shift.comp hφ.tendsto_atTop

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
/-- Helper for Chapter02 Theorem 2.5.9: any selector staying within a fixed bounded lag of a
cluster subsequence carries the same reference-value limit, because the reference sequence is
antitone and therefore gets squeezed between two fixed shifts of that cluster branch. -/
lemma nonmonotoneArmijo_referenceTendstoAlongBoundedLagSelector
    {cInf : ℝ} {φ κ : ℕ → ℕ}
    (h_reference_step :
      ∀ k,
        nonmonotoneArmijoReferenceValue f x (k + 1) (m (k + 1)) ≤
          nonmonotoneArmijoReferenceValue f x k (m k))
    (h_reference_tendsto :
      Tendsto (fun k ↦ nonmonotoneArmijoReferenceValue f x k (m k)) atTop (nhds cInf))
    (hφ : StrictMono φ)
    (hκ : ∀ n, φ n ≤ κ n ∧ κ n ≤ φ n + M) :
    Tendsto
      (fun n ↦ nonmonotoneArmijoReferenceValue f x (κ n) (m (κ n)))
      atTop
      (nhds cInf) := by
  let c : ℕ → ℝ := fun k ↦ nonmonotoneArmijoReferenceValue f x k (m k)
  have hc_antitone : Antitone c := by
    exact antitone_nat_of_succ_le h_reference_step
  have h_lower :
      ∀ n, c (φ n + M) ≤ c (κ n) := by
    intro n
    exact hc_antitone (hκ n).2
  have h_upper :
      ∀ n, c (κ n) ≤ c (φ n) := by
    intro n
    exact hc_antitone (hκ n).1
  have h_shifted :
      Tendsto (fun n ↦ c (φ n + M)) atTop (nhds cInf) := by
    -- The lower squeeze side is just the fixed-shift reference limit along `φ`.
    simpa [c] using
      nonmonotoneArmijo_referenceShiftedTendstoAlongCluster
        (f := f) (x := x) (m := m) h_reference_tendsto hφ M
  have h_base :
      Tendsto (fun n ↦ c (φ n)) atTop (nhds cInf) := by
    -- The upper squeeze side is the unshifted reference limit along `φ`.
    simpa [c] using
      nonmonotoneArmijo_referenceShiftedTendstoAlongCluster
        (f := f) (x := x) (m := m) h_reference_tendsto hφ 0
  exact
    tendsto_of_tendsto_of_tendsto_of_le_of_le
      h_shifted h_base
      h_lower
      h_upper

/-- Helper for Chapter02 Theorem 2.5.9: a selector whose indices stay within a bounded lag of a
base branch has a further subsequence with one constant lag. -/
lemma nonmonotoneArmijo_boundedLagSelector_hasConstantOffsetSubseq
    {φ κ : ℕ → ℕ}
    (hκ : ∀ n, φ n ≤ κ n ∧ κ n ≤ φ n + M) :
    ∃ j,
      j ≤ M ∧
        ∃ ν : ℕ → ℕ, StrictMono ν ∧ ∀ n, κ (ν n) = φ (ν n) + j := by
  classical
  have hOffset :
      ∀ n, ∃ j, j ≤ M ∧ κ n = φ n + j := by
    intro n
    rcases hκ n with ⟨hLower, hUpper⟩
    rcases Nat.exists_eq_add_of_le hLower with ⟨j, hjEq⟩
    use j
    constructor
    · rw [hjEq] at hUpper
      exact (add_le_add_iff_left (φ n)).mp hUpper
    · exact hjEq
  have hFrequentOffset :
      ∃ j, j ≤ M ∧ ∃ᶠ n in atTop, κ n = φ n + j := by
    by_contra hNo
    have hEventuallyNot :
        ∀ j, j ≤ M → ∃ N, ∀ n ≥ N, κ n ≠ φ n + j := by
      intro j hj
      have hNotFreq : ¬ ∃ᶠ n in atTop, κ n = φ n + j := by
        exact fun hBad ↦ hNo ⟨j, hj, hBad⟩
      rw [Filter.frequently_atTop] at hNotFreq
      push Not at hNotFreq
      exact hNotFreq
    choose N hN using hEventuallyNot
    let Nfun : ℕ → ℕ := fun j ↦ if hj : j ≤ M then N j hj else 0
    let Nmax : ℕ := (Finset.range (M + 1)).sup Nfun
    have hEventuallyAll :
        ∀ n ≥ Nmax, ∀ j, j ≤ M → κ n ≠ φ n + j := by
      intro n hn j hj
      have hNle : Nfun j ≤ Nmax := by
        exact Finset.le_sup (s := Finset.range (M + 1)) (f := Nfun)
          (Finset.mem_range.mpr (Nat.lt_succ_iff.mpr hj))
      have hNle' : N j hj ≤ Nmax := by
        simpa [Nfun, hj] using hNle
      exact hN j hj n (le_trans hNle' hn)
    have hFalse : ∀ᶠ n in (atTop : Filter ℕ), False := by
      exact Filter.eventually_atTop.2 ⟨Nmax, fun n hn ↦ by
        rcases hOffset n with ⟨j, hj, hjEq⟩
        exact hEventuallyAll n hn j hj hjEq⟩
    rcases Filter.eventually_atTop.1 hFalse with ⟨n0, hn0⟩
    exact hn0 n0 le_rfl
  rcases hFrequentOffset with ⟨j, hj, hFreq⟩
  obtain ⟨ν, hν, hνEq⟩ := Filter.extraction_of_frequently_atTop hFreq
  exact ⟨j, hj, ν, hν, hνEq⟩

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
/-- Helper for Chapter02 Theorem 2.5.9: every shifted later reference window
`nonmonotoneArmijoReferenceValue f x (φ n + j + M) (m (φ n + j + M))`
has a further strict-mono subsequence where its attainer occurs at one constant exact offset
`φ (ν n) + j + r` with `r ≤ M`. -/
lemma nonmonotoneArmijo_shiftedReferenceArgmax_hasConstantOffsetSubseq
    (h_m_le_M : ∀ k, m k ≤ M)
    {φ : ℕ → ℕ} {j : ℕ} :
    ∃ r,
      r ≤ M ∧
        ∃ ν : ℕ → ℕ, StrictMono ν ∧
          ∀ n,
            nonmonotoneArmijoReferenceValue f x (φ (ν n) + j + M) (m (φ (ν n) + j + M)) =
              f (x (φ (ν n) + j + r)) := by
  classical
  let κ : ℕ → ℕ := fun n ↦
    Classical.choose
      (nonmonotoneArmijo_reference_argmax
        (f := f) (x := x) (m := m) (φ n + j + M))
  have hκ_bounds :
      ∀ n, φ n + j ≤ κ n ∧ κ n ≤ φ n + j + M := by
    intro n
    rcases
        Classical.choose_spec
          (nonmonotoneArmijo_reference_argmax
            (f := f) (x := x) (m := m) (φ n + j + M)) with
      ⟨hlow, hhigh, -⟩
    have hmM : m (φ n + j + M) ≤ M := h_m_le_M (φ n + j + M)
    have hm_total : m (φ n + j + M) ≤ φ n + j + M := by
      exact le_trans hmM (Nat.le_add_left M (φ n + j))
    have hLower :
        φ n + j ≤ φ n + j + M - m (φ n + j + M) := by
      exact (Nat.le_sub_iff_add_le hm_total).2 <| by
        simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using
          add_le_add_left hmM (φ n + j)
    exact ⟨le_trans hLower hlow, hhigh⟩
  obtain ⟨r, hr, ν, hν, hκ_eq⟩ :=
    nonmonotoneArmijo_boundedLagSelector_hasConstantOffsetSubseq
      (M := M)
      (φ := fun n ↦ φ n + j)
      (κ := κ)
      hκ_bounds
  refine ⟨r, hr, ν, hν, ?_⟩
  intro n
  have hκ_value :
      nonmonotoneArmijoReferenceValue f x (φ (ν n) + j + M) (m (φ (ν n) + j + M)) =
        f (x (κ (ν n))) := by
    exact
      (Classical.choose_spec
        (nonmonotoneArmijo_reference_argmax
          (f := f) (x := x) (m := m) (φ (ν n) + j + M))).2.2
  simpa [hκ_eq n, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using hκ_value

/-- Helper for Chapter02 Theorem 2.5.9: two selectors staying in the same shifted memory window
have one common strict-mono subsequence where both selectors become fixed exact offsets from the
same base branch. -/
lemma nonmonotoneArmijo_shiftedWindowSelectors_haveJointConstantOffsetSubseq
    {φ κ θ : ℕ → ℕ} {j : ℕ}
    (hκ : ∀ n, φ n + j ≤ κ n ∧ κ n ≤ φ n + j + M)
    (hθ : ∀ n, φ n + j ≤ θ n ∧ θ n ≤ φ n + j + M) :
    ∃ r s, r ≤ M ∧ s ≤ M ∧
      ∃ ν : ℕ → ℕ, StrictMono ν ∧
        (∀ n, κ (ν n) = φ (ν n) + j + r) ∧
        ∀ n, θ (ν n) = φ (ν n) + j + s := by
  obtain ⟨r, hr, μ, hμ, hκ_eq⟩ :=
    nonmonotoneArmijo_boundedLagSelector_hasConstantOffsetSubseq
      (M := M)
      (φ := fun n ↦ φ n + j)
      (κ := κ)
      hκ
  obtain ⟨s, hs, ν, hν, hθ_eq⟩ :=
    nonmonotoneArmijo_boundedLagSelector_hasConstantOffsetSubseq
      (M := M)
      (φ := fun n ↦ φ (μ n) + j)
      (κ := θ ∘ μ)
      (by
        intro n
        simpa [Function.comp] using hθ (μ n))
  refine ⟨r, s, hr, hs, μ ∘ ν, ?_, ?_, ?_⟩
  · -- Composing the two extractions keeps one common strict-mono subsequence.
    intro a b hab
    exact hμ (hν hab)
  · intro n
    -- The first selector keeps its constant offset after the common extraction.
    simpa [Function.comp] using hκ_eq (ν n)
  · intro n
    -- The second selector was extracted on the already restricted branch `φ ∘ μ`.
    simpa [Function.comp] using hθ_eq n

omit [InnerProductSpace ℝ E] in
/-- Helper for Chapter02 Theorem 2.5.9: each shifted bounded-lag selector with vanishing
adjacent gaps yields, after extracting a constant-lag subsubsequence, one exact-shift adjacent-gap
sequence on the same base branch. -/
lemma nonmonotoneArmijo_shiftedSelectorGap_hasConstantOffsetSubseq
    {φ : ℕ → ℕ}
    (h_shiftedSelectorGap :
      ∀ j : ℕ,
        ∃ θj : ℕ → ℕ,
          (∀ n, φ n + j ≤ θj n ∧ θj n ≤ φ n + j + M) ∧
            Tendsto (fun n ↦ dist (x (θj n + 1)) (x (θj n))) atTop (nhds 0)) :
    ∀ j : ℕ,
      ∃ r : ℕ, r ≤ M ∧
        ∃ ν : ℕ → ℕ, StrictMono ν ∧
          Tendsto
            (fun n ↦ dist (x (φ (ν n) + (j + r) + 1)) (x (φ (ν n) + (j + r))))
            atTop
            (nhds 0) := by
  intro j
  rcases h_shiftedSelectorGap j with ⟨θj, hθj_bounds, hθj_gap⟩
  obtain ⟨r, hr, ν, hν, hθj_eq⟩ :=
    nonmonotoneArmijo_boundedLagSelector_hasConstantOffsetSubseq
      (M := M) (φ := fun n ↦ φ n + j) (κ := θj) hθj_bounds
  refine ⟨r, hr, ν, hν, ?_⟩
  -- Composing with the extracted subsubsequence turns the selector gap into an exact-shift gap.
  have hGapComp :
      Tendsto
        ((fun n ↦ dist (x (θj n + 1)) (x (θj n))) ∘ ν)
        atTop
        (nhds 0) :=
    hθj_gap.comp hν.tendsto_atTop
  have hGapEq :
      (fun n ↦ dist (x (φ (ν n) + (j + r) + 1)) (x (φ (ν n) + (j + r)))) =
        ((fun n ↦ dist (x (θj n + 1)) (x (θj n))) ∘ ν) := by
    funext n
    rw [Function.comp, hθj_eq n]
    simp [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]
  exact hGapEq.symm ▸ hGapComp

omit [InnerProductSpace ℝ E] in
/-- Helper for Chapter02 Theorem 2.5.9: if one branch converges to `xBar` and another branch
stays asymptotically at vanishing distance from it, then the second branch has the same limit. -/
lemma nonmonotoneArmijo_tendsto_of_tendsto_of_dist_tendsto_zero
    {xBar : E} {u v : ℕ → E}
    (hu : Tendsto u atTop (nhds xBar))
    (hDist : Tendsto (fun n ↦ dist (v n) (u n)) atTop (nhds 0)) :
    Tendsto v atTop (nhds xBar) := by
  apply Metric.tendsto_atTop.2
  intro ε hε
  rcases Metric.tendsto_atTop.1 hu (ε / 2) (by positivity) with ⟨Nu, hNu⟩
  rcases Metric.tendsto_atTop.1 hDist (ε / 2) (by positivity) with ⟨Nd, hNd⟩
  refine ⟨max Nu Nd, ?_⟩
  intro n hn
  have hu' : dist (u n) xBar < ε / 2 :=
    hNu n (le_trans (le_max_left _ _) hn)
  have hDist' : dist (v n) (u n) < ε / 2 := by
    have hDistAbs : |dist (v n) (u n)| < ε / 2 := by
      simpa [Real.dist_eq] using hNd n (le_trans (le_max_right _ _) hn)
    simpa [abs_of_nonneg (dist_nonneg : 0 ≤ dist (v n) (u n))] using hDistAbs
  calc
    dist (v n) xBar ≤ dist (v n) (u n) + dist (u n) xBar := dist_triangle _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add hDist' hu'
    _ = ε := by ring

omit [InnerProductSpace ℝ E] in
/-- Helper for Chapter02 Theorem 2.5.9: if two consecutive exact shifts converge along the same
cluster branch and a strict-mono subsubsequence makes their adjacent gap tend to `0`, then the two
shift limits coincide. -/
lemma nonmonotoneArmijo_exactShiftAdjacentLimits_eq_of_gapSubseq
    {φ ν : ℕ → ℕ} {j : ℕ} {yj yjSucc : E}
    (hν : StrictMono ν)
    (hShift :
      Tendsto (fun n ↦ x (φ n + j)) atTop (nhds yj))
    (hShiftSucc :
      Tendsto (fun n ↦ x (φ n + j + 1)) atTop (nhds yjSucc))
    (hGap :
      Tendsto
        (fun n ↦ dist (x (φ (ν n) + j + 1)) (x (φ (ν n) + j)))
        atTop
        (nhds 0)) :
    yjSucc = yj := by
  have hShiftSub :
      Tendsto (fun n ↦ x (φ (ν n) + j)) atTop (nhds yj) := by
    change Tendsto ((fun n ↦ x (φ n + j)) ∘ ν) atTop (nhds yj)
    exact hShift.comp hν.tendsto_atTop
  have hShiftSuccSub :
      Tendsto (fun n ↦ x (φ (ν n) + j + 1)) atTop (nhds yjSucc) := by
    change Tendsto ((fun n ↦ x (φ n + j + 1)) ∘ ν) atTop (nhds yjSucc)
    exact hShiftSucc.comp hν.tendsto_atTop
  have hShiftSuccToYj :
      Tendsto (fun n ↦ x (φ (ν n) + j + 1)) atTop (nhds yj) := by
    -- The vanishing adjacent gap transports the earlier exact-shift limit to the next shift.
    exact
      nonmonotoneArmijo_tendsto_of_tendsto_of_dist_tendsto_zero
        (xBar := yj)
        (u := fun n ↦ x (φ (ν n) + j))
        (v := fun n ↦ x (φ (ν n) + j + 1))
        hShiftSub
        hGap
  exact tendsto_nhds_unique hShiftSuccSub hShiftSuccToYj

omit [InnerProductSpace ℝ E] in
/-- Helper for Chapter02 Theorem 2.5.9: every shifted selector-gap package yields, after one
constant-offset extraction, a pair of consecutive exact shifts sharing the same limit. -/
lemma nonmonotoneArmijo_shiftedSelectorGap_yields_equalAdjacentShiftLimits
    {φ : ℕ → ℕ}
    (h_shiftedSelectorGap :
      ∀ j : ℕ,
        ∃ θj : ℕ → ℕ,
          (∀ n, φ n + j ≤ θj n ∧ θj n ≤ φ n + j + M) ∧
            Tendsto (fun n ↦ dist (x (θj n + 1)) (x (θj n))) atTop (nhds 0))
    (hShiftLimit :
      ∀ j, j ≤ 2 * M + 1 → ∃ yj, Tendsto (fun n ↦ x (φ n + j)) atTop (nhds yj)) :
    ∀ j, j ≤ M → ∃ r, r ≤ M ∧ ∃ y,
      Tendsto (fun n ↦ x (φ n + (j + r))) atTop (nhds y) ∧
        Tendsto (fun n ↦ x (φ n + (j + r) + 1)) atTop (nhds y) := by
  intro j hj
  rcases
      nonmonotoneArmijo_shiftedSelectorGap_hasConstantOffsetSubseq
        (x := x)
        (M := M)
        (φ := φ)
        h_shiftedSelectorGap
        j with
    ⟨r, hr, ν, hν, hGap⟩
  have hjr : j + r ≤ 2 * M + 1 := by
    omega
  have hjrSucc : j + r + 1 ≤ 2 * M + 1 := by
    omega
  rcases hShiftLimit (j + r) hjr with ⟨y, hShift⟩
  rcases hShiftLimit (j + r + 1) hjrSucc with ⟨ySucc, hShiftSucc⟩
  have hyEq : ySucc = y := by
    -- The constant-offset extraction converts the bounded-lag selector into one exact adjacent
    -- pair, so the two exact-shift limits agree by the zero-gap transport lemma.
    exact
      nonmonotoneArmijo_exactShiftAdjacentLimits_eq_of_gapSubseq
        (x := x)
        (φ := φ)
        (ν := ν)
        (j := j + r)
        hν
        hShift
        hShiftSucc
        (by simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using hGap)
  refine ⟨r, hr, y, hShift, ?_⟩
  simpa [Nat.add_assoc, hyEq] using hShiftSucc

omit [InnerProductSpace ℝ E] in
/-- Helper for Chapter02 Theorem 2.5.9: once every fixed-shift adjacent gap
`dist (x (φ n + j + 1)) (x (φ n + j))` tends to `0`, every fixed shift of the cluster branch
converges to the same accumulation point `xBar`. -/
lemma nonmonotoneArmijo_fixedShiftCluster_tendsto_of_stepGaps
    {xBar : E} {φ : ℕ → ℕ}
    (h_tendsto : Tendsto (fun n ↦ x (φ n)) atTop (nhds xBar))
    (hGap :
      ∀ j,
        j ≤ M →
          Tendsto
            (fun n ↦ dist (x (φ n + j + 1)) (x (φ n + j)))
            atTop
            (nhds 0)) :
    ∀ j,
      j ≤ M + 1 →
        Tendsto (fun n ↦ x (φ n + j)) atTop (nhds xBar) := by
  intro j hj
  induction j with
  | zero =>
      simpa using h_tendsto
  | succ j ih =>
      have hjM : j ≤ M := Nat.succ_le_succ_iff.mp hj
      have hPrev :
          Tendsto (fun n ↦ x (φ n + j)) atTop (nhds xBar) :=
        ih (le_trans hjM (Nat.le_succ M))
      -- The next fixed shift differs from the previous one by an adjacent gap already known to
      -- vanish, so it inherits the same cluster limit.
      simpa [Nat.add_assoc] using
        nonmonotoneArmijo_tendsto_of_tendsto_of_dist_tendsto_zero
          (u := fun n ↦ x (φ n + j))
          (v := fun n ↦ x (φ n + j + 1))
          hPrev
          (hGap j hjM)

omit [InnerProductSpace ℝ E] in
/-- Helper for Chapter02 Theorem 2.5.9: once a branch already has the exact adjacent-gap limits
required by `nonmonotoneArmijo_fixedShiftCluster_tendsto_of_stepGaps`, the whole memory block of
exact shifts converges back to the same accumulation point `xBar`. -/
lemma nonmonotoneArmijo_exactShiftCluster_tendsto_to_xBar
    {xBar : E} {φ : ℕ → ℕ}
    (hBase : Tendsto (fun n ↦ x (φ n)) atTop (nhds xBar))
    (hGap :
      ∀ j,
        j ≤ M →
          Tendsto
            (fun n ↦ dist (x (φ n + j + 1)) (x (φ n + j)))
            atTop
            (nhds 0)) :
    ∀ j,
      j ≤ M →
        Tendsto (fun n ↦ x (φ n + j)) atTop (nhds xBar) := by
  intro j hj
  -- The exact-gap theorem already propagates the base limit across all fixed shifts.
  exact
    nonmonotoneArmijo_fixedShiftCluster_tendsto_of_stepGaps
      (x := x)
      (M := M)
      (xBar := xBar)
      (φ := φ)
      hBase
      hGap
      j
      (Nat.le_succ_of_le hj)

/-- Helper for Chapter02 Theorem 2.5.9: on one exact branch `β`, a reference-value limit at
`β n` together with a next-value limit at `β n + 1` already forces the accepted Armijo
correction at `β n` to vanish. -/
lemma nonmonotoneArmijo_exactShiftCorrection_tendsto_zero_of_referenceAndNextValueLimit
    {cInf : ℝ} {β : ℕ → ℕ}
    (h_mem : ∀ k, x k ∈ initialSublevelSet f (x 0))
    (hc1 : 0 < c1)
    (h_descent :
      ∀ k,
        x k ∈ initialSublevelSet f (x 0) →
          inner ℝ (g k) (d k) ≤ -c1 * ‖g k‖ ^ (2 : ℕ))
    (h_lineSearch : IsNonmonotoneArmijoLineSearch f x g d α τ σ γ M m exp)
    (h_reference :
      Tendsto
        (fun n ↦ nonmonotoneArmijoReferenceValue f x (β n) (m (β n)))
        atTop
        (nhds cInf))
    (h_valueNext :
      Tendsto (fun n ↦ f (x (β n + 1))) atTop (nhds cInf)) :
    Tendsto
      (fun n ↦ α (β n) * (- inner ℝ (g (β n)) (d (β n))))
      atTop
      (nhds 0) := by
  have hDiff :
      Tendsto
        (fun n ↦
          nonmonotoneArmijoReferenceValue f x (β n) (m (β n)) -
            f (x (β n + 1)))
        atTop
        (nhds 0) := by
    -- The current reference value and the next exact iterate already share the same scalar limit.
    simpa using h_reference.sub h_valueNext
  have hScaled :
      Tendsto
        (fun n ↦
          γ * (α (β n) * (- inner ℝ (g (β n)) (d (β n)))))
        atTop
        (nhds 0) := by
    apply squeeze_zero
    · intro n
      have hAlpha_nonneg : 0 ≤ α (β n) := by
        rw [h_lineSearch.alpha_eq (β n), nonmonotoneArmijoStep]
        exact le_of_lt <| mul_pos (pow_pos h_lineSearch.sigma_mem_Ioo.1 _) h_lineSearch.tau_pos
      have hInner_nonpos : inner ℝ (g (β n)) (d (β n)) ≤ 0 := by
        have hNeg_nonpos : -c1 * ‖g (β n)‖ ^ (2 : ℕ) ≤ 0 := by
          nlinarith [hc1, sq_nonneg ‖g (β n)‖]
        exact le_trans (h_descent (β n) (h_mem (β n))) hNeg_nonpos
      have hCorrection_nonneg :
          0 ≤ α (β n) * (- inner ℝ (g (β n)) (d (β n))) := by
        exact mul_nonneg hAlpha_nonneg (neg_nonneg.mpr hInner_nonpos)
      exact mul_nonneg (le_of_lt h_lineSearch.gamma_mem_Ioo.1) hCorrection_nonneg
    · intro n
      have hAccepts :
          f (x (β n + 1)) ≤
            nonmonotoneArmijoReferenceValue f x (β n) (m (β n)) -
              γ * (α (β n) * (- inner ℝ (g (β n)) (d (β n)))) := by
        have hAccepted :
            nonmonotoneArmijoAcceptsAtExponent f x g d τ σ γ m (β n) (exp (β n)) :=
          h_lineSearch.acceptsAtExponent (β n)
        rw [nonmonotoneArmijoAcceptsAtExponent_iff] at hAccepted
        calc
          f (x (β n + 1)) =
              f (x (β n) + nonmonotoneArmijoStep τ σ (exp (β n)) • d (β n)) := by
            rw [h_lineSearch.update (β n), h_lineSearch.alpha_eq (β n)]
          _ ≤
              nonmonotoneArmijoReferenceValue f x (β n) (m (β n)) +
                γ * nonmonotoneArmijoStep τ σ (exp (β n)) *
                  inner ℝ (g (β n)) (d (β n)) :=
            hAccepted
          _ =
              nonmonotoneArmijoReferenceValue f x (β n) (m (β n)) +
                γ * α (β n) * inner ℝ (g (β n)) (d (β n)) := by
            rw [h_lineSearch.alpha_eq (β n)]
          _ =
              nonmonotoneArmijoReferenceValue f x (β n) (m (β n)) -
                γ * (α (β n) * (- inner ℝ (g (β n)) (d (β n)))) := by
            ring
      have hGapNonneg :
          0 ≤
            nonmonotoneArmijoReferenceValue f x (β n) (m (β n)) -
              γ * (α (β n) * (-inner ℝ (g (β n)) (d (β n)))) -
                f (x (β n + 1)) := by
        exact sub_nonneg.mpr hAccepts
      have hGapNonneg' :
          0 ≤
            (nonmonotoneArmijoReferenceValue f x (β n) (m (β n)) - f (x (β n + 1))) -
              γ * (α (β n) * (-inner ℝ (g (β n)) (d (β n)))) := by
        simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using hGapNonneg
      exact sub_nonneg.mp hGapNonneg'
    · exact hDiff
  have hGamma_ne : γ ≠ 0 := ne_of_gt h_lineSearch.gamma_mem_Ioo.1
  have hRescaled :
      Tendsto
        (fun n ↦
          γ⁻¹ * (γ * (α (β n) * (- inner ℝ (g (β n)) (d (β n))))))
        atTop
        (nhds 0) := by
    simpa using (tendsto_const_nhds.mul hScaled)
  simpa [mul_assoc, hGamma_ne] using hRescaled

/-- Helper for Chapter02 Theorem 2.5.9: on one extracted cluster branch, if the shifted
reference values and the exact shifted iterates both converge to the same scalar limit `cInf`,
then the accepted Armijo correction at every exact shift tends to `0`. -/
lemma nonmonotoneArmijo_exactShiftCorrection_tendsto_zero_of_referenceAndValueLimits
    {cInf : ℝ} {φ : ℕ → ℕ}
    (h_mem : ∀ k, x k ∈ initialSublevelSet f (x 0))
    (hc1 : 0 < c1)
    (h_descent :
      ∀ k,
        x k ∈ initialSublevelSet f (x 0) →
          inner ℝ (g k) (d k) ≤ -c1 * ‖g k‖ ^ (2 : ℕ))
    (h_lineSearch : IsNonmonotoneArmijoLineSearch f x g d α τ σ γ M m exp)
    (h_reference :
      ∀ j,
        j ≤ M →
          Tendsto
            (fun n ↦ nonmonotoneArmijoReferenceValue f x (φ n + j) (m (φ n + j)))
            atTop
            (nhds cInf))
    (h_value :
      ∀ j,
        j ≤ M + 1 →
          Tendsto (fun n ↦ f (x (φ n + j))) atTop (nhds cInf)) :
    ∀ j,
      j ≤ M →
        Tendsto
          (fun n ↦ α (φ n + j) * (- inner ℝ (g (φ n + j)) (d (φ n + j))))
          atTop
          (nhds 0) := by
  intro j hj
  -- The fixed-shift family is just the one-step correction bridge specialized to
  -- `β n = φ n + j`.
  exact
    nonmonotoneArmijo_exactShiftCorrection_tendsto_zero_of_referenceAndNextValueLimit
      (f := f)
      (x := x)
      (g := g)
      (d := d)
      (α := α)
      (τ := τ)
      (σ := σ)
      (γ := γ)
      (c1 := c1)
      (M := M)
      (m := m)
      (exp := exp)
      (β := fun n ↦ φ n + j)
      h_mem
      hc1
      h_descent
      h_lineSearch
      (by simpa using h_reference j hj)
      (by simpa [Nat.add_assoc] using h_value (j + 1) (Nat.succ_le_succ hj))

/-- Helper for Chapter02 Theorem 2.5.9: once the exact Armijo corrections vanish on one
extracted branch, the exact adjacent step gaps on that branch also tend to `0`. -/
lemma nonmonotoneArmijo_exactShiftGapFamily_of_exactShiftCorrection
    {φ : ℕ → ℕ}
    (h_mem : ∀ k, x k ∈ initialSublevelSet f (x 0))
    (hc1 : 0 < c1) (hc2 : 0 < c2)
    (h_descent :
      ∀ k,
        x k ∈ initialSublevelSet f (x 0) →
          inner ℝ (g k) (d k) ≤ -c1 * ‖g k‖ ^ (2 : ℕ))
    (h_dir_bound :
      ∀ k,
        x k ∈ initialSublevelSet f (x 0) →
          ‖d k‖ ≤ c2 * ‖g k‖)
    (h_lineSearch : IsNonmonotoneArmijoLineSearch f x g d α τ σ γ M m exp)
    (h_correction :
      ∀ j,
        j ≤ M →
          Tendsto
            (fun n ↦ α (φ n + j) * (-inner ℝ (g (φ n + j)) (d (φ n + j))))
            atTop
            (nhds 0)) :
    ∀ j,
      j ≤ M →
        Tendsto
          (fun n ↦ dist (x (φ n + j + 1)) (x (φ n + j)))
          atTop
          (nhds 0) := by
  intro j hj
  -- Apply the concrete exact selector `θj n = φ n + j` to the step-gap theorem.
  simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using
    nonmonotoneArmijo_theta_step_gap_tendsto_zero
      (f := f)
      (x := x)
      (g := g)
      (d := d)
      (α := α)
      (τ := τ)
      (σ := σ)
      (γ := γ)
      (c1 := c1)
      (c2 := c2)
      (M := M)
      (m := m)
      (exp := exp)
      (θ := fun n ↦ φ n + j)
      h_mem
      hc1
      hc2
      h_descent
      h_dir_bound
      h_lineSearch
      (h_correction j hj)

/-- Helper for Chapter02 Theorem 2.5.9: once the extracted branch `φ` has the exact shifted
objective limits needed by the correction-to-gap transport, the existing exact-shift API returns
convergence of every shift `x (φ n + j)` in the full memory block back to `xBar`. -/
lemma nonmonotoneArmijo_exactShiftCluster_tendsto_to_xBar_of_valueLimitsOnBranch
    {xBar : E} {cInf : ℝ} {φ : ℕ → ℕ}
    (h_mem : ∀ k, x k ∈ initialSublevelSet f (x 0))
    (hc1 : 0 < c1) (hc2 : 0 < c2)
    (h_descent :
      ∀ k,
        x k ∈ initialSublevelSet f (x 0) →
          inner ℝ (g k) (d k) ≤ -c1 * ‖g k‖ ^ (2 : ℕ))
    (h_dir_bound :
      ∀ k,
        x k ∈ initialSublevelSet f (x 0) →
          ‖d k‖ ≤ c2 * ‖g k‖)
    (h_lineSearch : IsNonmonotoneArmijoLineSearch f x g d α τ σ γ M m exp)
    (hBase : Tendsto (fun n ↦ x (φ n)) atTop (nhds xBar))
    (h_reference :
      ∀ j,
        j ≤ M →
          Tendsto
            (fun n ↦ nonmonotoneArmijoReferenceValue f x (φ n + j) (m (φ n + j)))
            atTop
            (nhds cInf))
    (h_value :
      ∀ j,
        j ≤ M + 1 →
          Tendsto (fun n ↦ f (x (φ n + j))) atTop (nhds cInf)) :
    ∀ j,
      j ≤ M →
        Tendsto (fun n ↦ x (φ n + j)) atTop (nhds xBar) := by
  have hCorrection :
      ∀ j,
        j ≤ M →
          Tendsto
            (fun n ↦ α (φ n + j) * (- inner ℝ (g (φ n + j)) (d (φ n + j))))
            atTop
            (nhds 0) := by
    -- The exact shifted scalar limits turn the accepted Armijo inequalities into vanishing exact
    -- corrections on the same branch.
    exact
      nonmonotoneArmijo_exactShiftCorrection_tendsto_zero_of_referenceAndValueLimits
        (f := f)
        (x := x)
        (g := g)
        (d := d)
        (α := α)
        (τ := τ)
        (σ := σ)
        (γ := γ)
        (c1 := c1)
        (M := M)
        (m := m)
        (exp := exp)
        h_mem
        hc1
        h_descent
        h_lineSearch
        h_reference
        h_value
  have hGap :
      ∀ j,
        j ≤ M →
          Tendsto
            (fun n ↦ dist (x (φ n + j + 1)) (x (φ n + j)))
            atTop
            (nhds 0) := by
    -- The exact-correction vanishing already packages the exact adjacent-gap limits needed by
    -- the fixed-shift cluster transport.
    exact
      nonmonotoneArmijo_exactShiftGapFamily_of_exactShiftCorrection
        (f := f)
        (x := x)
        (g := g)
        (d := d)
        (α := α)
        (τ := τ)
        (σ := σ)
        (γ := γ)
        (c1 := c1)
        (c2 := c2)
        (M := M)
        (m := m)
        (exp := exp)
        h_mem
        hc1
        hc2
        h_descent
        h_dir_bound
        h_lineSearch
        hCorrection
  -- With the exact adjacent gaps in hand, the earlier exact-shift cluster theorem finishes the
  -- transport back to `xBar` across the whole memory block.
  exact
    nonmonotoneArmijo_exactShiftCluster_tendsto_to_xBar
      (x := x)
      (M := M)
      (xBar := xBar)
      (φ := φ)
      hBase
      hGap

/-- Helper for Chapter02 Theorem 2.5.9: on one extracted branch `φ`, the compact exact-shift
limit family and the canonical drop-selector package are intended to force every exact shifted
objective value `f (x (φ n + j))` to converge to the common reference limit `cInf`. -/
lemma nonmonotoneArmijo_exactShiftValue_tendsto_referenceLimit_of_shiftLimitsAndSelectorCorrections
    {grad : E → E} {cInf : ℝ} {φ : ℕ → ℕ}
    (h_compact : IsCompact (initialSublevelSet f (x 0)))
    (h_hasGradient :
      ∀ y ∈ initialSublevelSet f (x 0), HasGradientVectorAt f (grad y) y)
    (h_mem : ∀ k, x k ∈ initialSublevelSet f (x 0))
    (hc1 : 0 < c1) (hc2 : 0 < c2)
    (h_descent :
      ∀ k,
        x k ∈ initialSublevelSet f (x 0) →
          inner ℝ (g k) (d k) ≤ -c1 * ‖g k‖ ^ (2 : ℕ))
    (h_dir_bound :
      ∀ k,
        x k ∈ initialSublevelSet f (x 0) →
          ‖d k‖ ≤ c2 * ‖g k‖)
    (h_lineSearch : IsNonmonotoneArmijoLineSearch f x g d α τ σ γ M m exp)
    (h_reference_tendsto :
      Tendsto (fun k ↦ nonmonotoneArmijoReferenceValue f x k (m k)) atTop (nhds cInf))
    (hφ : StrictMono φ)
    (hShift :
      ∀ j, j ≤ 2 * M + 2 → ∃ yj, Tendsto (fun n ↦ x (φ n + j)) atTop (nhds yj))
    (h_smallCorrectionSelector :
      ∃ ψ : ℕ → ℕ,
        (∀ k, k ≤ ψ k ∧ ψ k ≤ k + M) ∧
          Tendsto
            (fun k ↦ α (ψ k) * (-inner ℝ (g (ψ k)) (d (ψ k))))
            atTop
            (nhds 0) ∧
          ∀ k,
            nonmonotoneArmijoReferenceValue f x (k + M + 1) (m (k + M + 1)) =
              f (x (ψ k + 1))) :
    ∀ j,
      j ≤ M + 1 →
        Tendsto (fun n ↦ f (x (φ n + j))) atTop (nhds cInf) := by
  intro j hj
  classical
  rcases hShift j (by omega) with ⟨yj, hyj⟩
  have hyj_mem : yj ∈ initialSublevelSet f (x 0) := by
    -- Closedness of the compact initial sublevel set keeps every exact-shift cluster limit in
    -- the same compact domain where the gradient witnesses live.
    exact h_compact.isClosed.mem_of_tendsto hyj <|
      Eventually.of_forall fun n ↦ h_mem (φ n + j)
  have hContYj : ContinuousAt f yj := by
    -- The gradient witness at the exact-shift limit gives the continuity needed to pass to
    -- objective-value limits.
    exact (h_hasGradient yj hyj_mem).differentiableAt.continuousAt
  have hValueToYj :
      Tendsto (fun n ↦ f (x (φ n + j))) atTop (nhds (f yj)) := by
    exact hContYj.tendsto.comp hyj
  have hReferenceShifted :
      Tendsto
        (fun n ↦ nonmonotoneArmijoReferenceValue f x (φ n + j) (m (φ n + j)))
        atTop
        (nhds cInf) := by
    -- Every fixed shifted reference branch inherits the common reference limit from the full
    -- antitone reference sequence.
    exact
      nonmonotoneArmijo_referenceShiftedTendstoAlongCluster
        (f := f)
        (x := x)
        (m := m)
        h_reference_tendsto
        hφ
        j
  have hyj_le : f yj ≤ cInf := by
    -- The current exact iterate value is always dominated by the corresponding reference value.
    exact
      le_of_tendsto_of_tendsto'
        hValueToYj
        hReferenceShifted
        (fun n ↦
          nonmonotoneArmijo_currentValue_le_referenceValue
            (f := f)
            (x := x)
            (m := m)
            (φ n + j))
  obtain ⟨ψ, hψ_bounds, hψ_small, hψ_attainer⟩ := h_smallCorrectionSelector
  obtain ⟨s, hs, ν, hν, hψ_eq⟩ :=
    nonmonotoneArmijo_boundedLagSelector_hasConstantOffsetSubseq
      (M := M)
      (φ := fun n ↦ φ n + j)
      (κ := fun n ↦ ψ (φ n + j))
      (by
        intro n
        simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using hψ_bounds (φ n + j))
  have hφν : StrictMono (fun n ↦ φ (ν n)) := by
    intro a b hab
    exact hφ (hν hab)
  have hSelectorCorrectionSub :
      Tendsto
        (fun n ↦ α (φ (ν n) + j + s) * (- inner ℝ (g (φ (ν n) + j + s)) (d (φ (ν n) + j + s))))
        atTop
        (nhds 0) := by
    have hComp :
        Tendsto
          ((fun k ↦ α (ψ k) * (- inner ℝ (g (ψ k)) (d (ψ k)))) ∘ fun n ↦ φ (ν n) + j)
          atTop
          (nhds 0) := by
      exact hψ_small.comp (StrictMono.tendsto_atTop <| by
        intro a b hab
        exact Nat.add_lt_add_right (hφν hab) j)
    have hCompEq :
        ((fun k ↦ α (ψ k) * (- inner ℝ (g (ψ k)) (d (ψ k)))) ∘ fun n ↦ φ (ν n) + j) =
          fun n ↦
            α (φ (ν n) + j + s) * (- inner ℝ (g (φ (ν n) + j + s)) (d (φ (ν n) + j + s))) := by
      funext n
      rw [Function.comp, hψ_eq n]
    exact hCompEq ▸ hComp
  have hReferenceLater :
      Tendsto
        (fun n ↦ nonmonotoneArmijoReferenceValue f x (φ (ν n) + j + (M + 1))
          (m (φ (ν n) + j + (M + 1))))
        atTop
        (nhds cInf) := by
    have hShifted :
        Tendsto
          (fun n ↦ nonmonotoneArmijoReferenceValue f x (φ n + (j + (M + 1)))
            (m (φ n + (j + (M + 1)))))
          atTop
          (nhds cInf) := by
      exact
        nonmonotoneArmijo_referenceShiftedTendstoAlongCluster
          (f := f)
          (x := x)
          (m := m)
          h_reference_tendsto
          hφ
          (j + (M + 1))
    have hComp :
        Tendsto
          ((fun n ↦ nonmonotoneArmijoReferenceValue f x (φ n + (j + (M + 1)))
            (m (φ n + (j + (M + 1))))) ∘ ν)
          atTop
          (nhds cInf) :=
      hShifted.comp hν.tendsto_atTop
    have hCompEq :
        ((fun n ↦ nonmonotoneArmijoReferenceValue f x (φ n + (j + (M + 1)))
          (m (φ n + (j + (M + 1))))) ∘ ν) =
          fun n ↦ nonmonotoneArmijoReferenceValue f x (φ (ν n) + j + (M + 1))
            (m (φ (ν n) + j + (M + 1))) := by
      funext n
      simp [Function.comp, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]
    exact hCompEq ▸ hComp
  have hReferenceAttainer :
      Tendsto
        (fun n ↦ f (x (φ (ν n) + j + s + 1)))
        atTop
        (nhds cInf) := by
    have hEq :
        (fun n ↦
          nonmonotoneArmijoReferenceValue f x (φ (ν n) + j + (M + 1))
            (m (φ (ν n) + j + (M + 1)))) =
          fun n ↦ f (x (φ (ν n) + j + s + 1)) := by
      funext n
      have hAttainer := hψ_attainer (φ (ν n) + j)
      rw [hψ_eq n] at hAttainer
      simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using hAttainer
    exact hEq.symm ▸ hReferenceLater
  have hGapSub :
      Tendsto
        (fun n ↦ dist (x (φ (ν n) + j + s + 1)) (x (φ (ν n) + j + s)))
        atTop
        (nhds 0) := by
    -- The canonical selector keeps the small correction and the later reference attainer on the
    -- same strict-mono branch, so the exact adjacent gap at offset `j + s` now tends to `0`.
    simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using
      nonmonotoneArmijo_theta_step_gap_tendsto_zero
        (f := f)
        (x := x)
        (g := g)
        (d := d)
        (α := α)
        (τ := τ)
        (σ := σ)
        (γ := γ)
        (c1 := c1)
        (c2 := c2)
        (M := M)
        (m := m)
        (exp := exp)
        (θ := fun n ↦ φ (ν n) + j + s)
        h_mem
        hc1
        hc2
        h_descent
        h_dir_bound
        h_lineSearch
        hSelectorCorrectionSub
  have hjs : j + s ≤ 2 * M + 2 := by
    omega
  have hjsSucc : j + s + 1 ≤ 2 * M + 2 := by
    omega
  rcases hShift (j + s) hjs with ⟨yjs, hyjs⟩
  rcases hShift (j + s + 1) hjsSucc with ⟨yjsSucc, hyjsSucc⟩
  have hyjs_mem : yjs ∈ initialSublevelSet f (x 0) := by
    exact h_compact.isClosed.mem_of_tendsto hyjs <|
      Eventually.of_forall fun n ↦ h_mem (φ n + (j + s))
  have hyjsSucc_mem : yjsSucc ∈ initialSublevelSet f (x 0) := by
    exact h_compact.isClosed.mem_of_tendsto hyjsSucc <|
      Eventually.of_forall fun n ↦ h_mem (φ n + (j + s + 1))
  have hContYjsSucc : ContinuousAt f yjsSucc := by
    exact (h_hasGradient yjsSucc hyjsSucc_mem).differentiableAt.continuousAt
  have hValueSuccSub :
      Tendsto (fun n ↦ f (x (φ (ν n) + j + s + 1))) atTop (nhds (f yjsSucc)) := by
    have hShiftSuccSub :
        Tendsto (fun n ↦ x (φ (ν n) + j + s + 1)) atTop (nhds yjsSucc) := by
      have hShiftSuccSubComp :
          Tendsto (fun n ↦ x (φ (ν n) + (j + s + 1))) atTop (nhds yjsSucc) :=
        hyjsSucc.comp hν.tendsto_atTop
      simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using hShiftSuccSubComp
    exact hContYjsSucc.tendsto.comp hShiftSuccSub
  have hcInf_eq_fyjsSucc : cInf = f yjsSucc := by
    exact tendsto_nhds_unique hReferenceAttainer hValueSuccSub
  have hyEq : yjsSucc = yjs := by
    exact
      nonmonotoneArmijo_exactShiftAdjacentLimits_eq_of_gapSubseq
        (x := x)
        (φ := φ)
        (ν := ν)
        (j := j + s)
        hν
        hyjs
        hyjsSucc
        (by simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using hGapSub)
  have hcInf_eq_fyjs : cInf = f yjs := by
    simpa [hyEq] using hcInf_eq_fyjsSucc
  -- Route correction: the canonical drop-selector now keeps both the small correction and the
  -- later reference attainer on the same branch, so the old independent argmax extraction is gone.
  have hContYjs : ContinuousAt f yjs := by
    exact (h_hasGradient yjs hyjs_mem).differentiableAt.continuousAt
  have hValueSubBase :
      Tendsto (fun n ↦ f (x (φ (ν n) + j + s))) atTop (nhds cInf) := by
    -- The constant-offset attainer already identifies the farthest exact shift `j + s` with the
    -- scalar reference limit `cInf` on the extracted branch `φ ∘ ν`.
    have hShiftSub :
        Tendsto (fun n ↦ x (φ (ν n) + j + s)) atTop (nhds yjs) := by
      have hShiftSubComp :
          Tendsto (fun n ↦ x (φ (ν n) + (j + s))) atTop (nhds yjs) :=
        hyjs.comp hν.tendsto_atTop
      simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using hShiftSubComp
    have hValueToYjs :
        Tendsto (fun n ↦ f (x (φ (ν n) + j + s))) atTop (nhds (f yjs)) := by
      exact hContYjs.tendsto.comp hShiftSub
    simpa [hcInf_eq_fyjs] using hValueToYjs
  have hValueBackward :
      ∀ t,
        t ≤ s →
          Tendsto (fun n ↦ f (x (φ (ν n) + j + (s - t)))) atTop (nhds cInf) := by
    intro t
    induction t with
    | zero =>
        intro ht
        -- The backward propagation starts from the already identified shift `j + s`.
        simpa using hValueSubBase
    | succ t ih =>
        intro ht
        have ht_le : t ≤ s := Nat.le_of_succ_le ht
        have hNext :
            Tendsto (fun n ↦ f (x (φ (ν n) + j + (s - t)))) atTop (nhds cInf) :=
          ih ht_le
        have hstep_eq : j + (s - Nat.succ t) + 1 = j + (s - t) := by
          omega
        have hCurrentBound : j + (s - Nat.succ t) ≤ 2 * M + 2 := by
          omega
        have hNextBound : j + (s - t) ≤ 2 * M + 2 := by
          omega
        rcases hShift (j + (s - Nat.succ t)) hCurrentBound with ⟨yCurr, hyCurr⟩
        rcases hShift (j + (s - t)) hNextBound with ⟨yNext, hyNext⟩
        have hyCurr_mem : yCurr ∈ initialSublevelSet f (x 0) := by
          exact h_compact.isClosed.mem_of_tendsto hyCurr <|
            Eventually.of_forall fun n ↦ h_mem (φ n + (j + (s - Nat.succ t)))
        have hyNext_mem : yNext ∈ initialSublevelSet f (x 0) := by
          exact h_compact.isClosed.mem_of_tendsto hyNext <|
            Eventually.of_forall fun n ↦ h_mem (φ n + (j + (s - t)))
        have hContYNext : ContinuousAt f yNext := by
          exact (h_hasGradient yNext hyNext_mem).differentiableAt.continuousAt
        have hShiftNextSub :
            Tendsto (fun n ↦ x (φ (ν n) + j + (s - t))) atTop (nhds yNext) := by
          have hShiftNextSubComp :
              Tendsto (fun n ↦ x (φ (ν n) + (j + (s - t)))) atTop (nhds yNext) :=
            hyNext.comp hν.tendsto_atTop
          simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using hShiftNextSubComp
        have hValueToYNext :
            Tendsto (fun n ↦ f (x (φ (ν n) + j + (s - t)))) atTop (nhds (f yNext)) := by
          exact hContYNext.tendsto.comp hShiftNextSub
        have hcInf_eq_fyNext : cInf = f yNext := by
          exact tendsto_nhds_unique hNext hValueToYNext
        have hReferenceCurr :
            Tendsto
              (fun n ↦
                nonmonotoneArmijoReferenceValue f x (φ (ν n) + j + (s - Nat.succ t))
                  (m (φ (ν n) + j + (s - Nat.succ t))))
              atTop
              (nhds cInf) := by
          -- Every backward step keeps the same extracted branch and only changes the fixed shift.
          simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using
            nonmonotoneArmijo_referenceShiftedTendstoAlongCluster
              (f := f)
              (x := x)
              (m := m)
              h_reference_tendsto
              hφν
              (j + (s - Nat.succ t))
        have hNextForCorrection :
            Tendsto
              (fun n ↦ f (x ((φ (ν n) + j + (s - Nat.succ t)) + 1)))
              atTop
              (nhds cInf) := by
          convert hNext using 1
          funext n
          have hinner :
              (φ (ν n) + j + (s - Nat.succ t)) + 1 =
                φ (ν n) + j + (s - t) := by
            calc
              (φ (ν n) + j + (s - Nat.succ t)) + 1
                  = φ (ν n) + (j + (s - Nat.succ t) + 1) := by omega
              _ = φ (ν n) + (j + (s - t)) := by rw [hstep_eq]
              _ = φ (ν n) + j + (s - t) := by omega
          simp [hinner]
        have hCorrectionCurr :
            Tendsto
              (fun n ↦
                α (φ (ν n) + j + (s - Nat.succ t)) *
                  (- inner ℝ
                    (g (φ (ν n) + j + (s - Nat.succ t)))
                    (d (φ (ν n) + j + (s - Nat.succ t)))))
              atTop
              (nhds 0) := by
          -- The current shifted reference limit and the already propagated next-value limit force
          -- the current exact Armijo correction to vanish.
          exact
            nonmonotoneArmijo_exactShiftCorrection_tendsto_zero_of_referenceAndNextValueLimit
              (f := f)
              (x := x)
              (g := g)
              (d := d)
              (α := α)
              (τ := τ)
              (σ := σ)
              (γ := γ)
              (c1 := c1)
              (M := M)
              (m := m)
              (exp := exp)
              (β := fun n ↦ φ (ν n) + j + (s - Nat.succ t))
              h_mem
              hc1
              h_descent
              h_lineSearch
              hReferenceCurr
              hNextForCorrection
        have hGapCurr :
            Tendsto
              (fun n ↦
                dist
                  (x (φ (ν n) + j + (s - Nat.succ t) + 1))
                  (x (φ (ν n) + j + (s - Nat.succ t))))
              atTop
              (nhds 0) := by
          -- Once the current exact correction vanishes, the exact adjacent gap at that shift also
          -- vanishes on the same extracted branch.
          simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using
            nonmonotoneArmijo_theta_step_gap_tendsto_zero
              (f := f)
              (x := x)
              (g := g)
              (d := d)
              (α := α)
              (τ := τ)
              (σ := σ)
              (γ := γ)
              (c1 := c1)
              (c2 := c2)
              (M := M)
              (m := m)
              (exp := exp)
              (θ := fun n ↦ φ (ν n) + j + (s - Nat.succ t))
              h_mem
              hc1
              hc2
              h_descent
              h_dir_bound
              h_lineSearch
              hCorrectionCurr
        have hyEqCurr : yNext = yCurr := by
          -- The zero adjacent gap identifies the two consecutive exact-shift limits.
          have hShiftNextExact :
              Tendsto
                (fun n ↦ x (φ n + (j + (s - Nat.succ t)) + 1))
                atTop
                (nhds yNext) := by
            have hShiftNextEq :
                (fun n ↦ x (φ n + (j + (s - Nat.succ t)) + 1)) =
                  fun n ↦ x (φ n + (j + (s - t))) := by
              funext n
              congr 1
              omega
            exact hShiftNextEq.symm ▸ hyNext
          exact
            nonmonotoneArmijo_exactShiftAdjacentLimits_eq_of_gapSubseq
              (x := x)
              (φ := φ)
              (ν := ν)
              (j := j + (s - Nat.succ t))
              hν
              hyCurr
              hShiftNextExact
              (by simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using hGapCurr)
        have hContYCurr : ContinuousAt f yCurr := by
          exact (h_hasGradient yCurr hyCurr_mem).differentiableAt.continuousAt
        have hShiftCurrSub :
            Tendsto (fun n ↦ x (φ (ν n) + j + (s - Nat.succ t))) atTop (nhds yCurr) := by
          have hShiftCurrSubComp :
              Tendsto (fun n ↦ x (φ (ν n) + (j + (s - Nat.succ t)))) atTop (nhds yCurr) :=
            hyCurr.comp hν.tendsto_atTop
          simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using hShiftCurrSubComp
        have hcInf_eq_fyCurr : cInf = f yCurr := by
          -- The adjacent-limit identification transports the scalar equality one step backward.
          simpa [hyEqCurr] using hcInf_eq_fyNext
        have hValueToYCurr :
            Tendsto
              (fun n ↦ f (x (φ (ν n) + j + (s - Nat.succ t))))
              atTop
              (nhds (f yCurr)) := by
          exact hContYCurr.tendsto.comp hShiftCurrSub
        simpa [hcInf_eq_fyCurr] using hValueToYCurr
  have hValueSubYj :
      Tendsto (fun n ↦ f (x (φ (ν n) + j))) atTop (nhds cInf) := by
    -- Taking the endpoint `t = s` of the backward induction returns the original exact shift `j`.
    simpa using hValueBackward s le_rfl
  have hValueToYjSub :
      Tendsto (fun n ↦ f (x (φ (ν n) + j))) atTop (nhds (f yj)) := by
    -- The full-branch value limit to `f yj` remains valid after restricting to the extracted
    -- subsequence `ν`.
    have hComp :
        Tendsto ((fun n ↦ f (x (φ n + j))) ∘ ν) atTop (nhds (f yj)) :=
      hValueToYj.comp hν.tendsto_atTop
    have hCompEq :
        ((fun n ↦ f (x (φ n + j))) ∘ ν) =
          fun n ↦ f (x (φ (ν n) + j)) := by
      funext n
      simp [Function.comp, Nat.add_comm]
    exact hCompEq.symm ▸ hComp
  have hcInf_eq_fyj : cInf = f yj := by
    exact tendsto_nhds_unique hValueSubYj hValueToYjSub
  -- The subbranch identifies the original exact-shift limit with `cInf`, so the full branch
  -- already converges to the desired reference limit.
  simpa [hcInf_eq_fyj] using hValueToYj

/-- Helper for Chapter02 Theorem 2.5.9: once every exact shift in one full memory block already
converges back to the same cluster point `xBar`, the corresponding shifted objective values must
converge to the common reference limit `cInf`. -/
lemma nonmonotoneArmijo_exactShiftValue_tendsto_of_commonShiftLimit
    {grad : E → E} {xBar : E} {cInf : ℝ} {φ : ℕ → ℕ}
    (h_hasGradient :
      ∀ y ∈ initialSublevelSet f (x 0), HasGradientVectorAt f (grad y) y)
    (h_lineSearch : IsNonmonotoneArmijoLineSearch f x g d α τ σ γ M m exp)
    (hxBar_mem : xBar ∈ initialSublevelSet f (x 0))
    (h_reference :
      ∀ j,
        j ≤ M + 1 →
          Tendsto
            (fun n ↦ nonmonotoneArmijoReferenceValue f x (φ n + j) (m (φ n + j)))
            atTop
            (nhds cInf))
    (hShift :
      ∀ j,
        j ≤ M + 1 →
          Tendsto (fun n ↦ x (φ n + j)) atTop (nhds xBar)) :
    ∀ j,
      j ≤ M + 1 →
        Tendsto (fun n ↦ f (x (φ n + j))) atTop (nhds cInf) := by
  have hCont : ContinuousAt f xBar := by
    -- The gradient witness at `xBar` gives the continuity needed to transport all exact shifts
    -- to objective-value limits.
    exact (h_hasGradient xBar hxBar_mem).differentiableAt.continuousAt
  have hValueToFxBar :
      ∀ j,
        j ≤ M + 1 →
          Tendsto (fun n ↦ f (x (φ n + j))) atTop (nhds (f xBar)) := by
    intro j hj
    -- Every exact shift already converges to `xBar`, so continuity sends it to `f xBar`.
    exact hCont.tendsto.comp (hShift j hj)
  have hm_le_M : ∀ k, m k ≤ M := by
    intro k
    induction k with
    | zero =>
        simp [h_lineSearch.m_zero]
    | succ k ih =>
        exact le_trans (h_lineSearch.m_step k) (Nat.min_le_right _ _)
  classical
  let κ : ℕ → ℕ := fun n ↦
    Classical.choose
      (nonmonotoneArmijo_reference_argmax
        (f := f) (x := x) (m := m) (φ n + M))
  have hκ_bounds :
      ∀ n,
        φ n ≤ κ n ∧
          κ n ≤ φ n + M ∧
            nonmonotoneArmijoReferenceValue f x (φ n + M) (m (φ n + M)) =
              f (x (κ n)) := by
    intro n
    rcases
        Classical.choose_spec
          (nonmonotoneArmijo_reference_argmax
            (f := f) (x := x) (m := m) (φ n + M)) with
      ⟨hlow, hhigh, hEq⟩
    have hmM : m (φ n + M) ≤ M := hm_le_M (φ n + M)
    have hm_total : m (φ n + M) ≤ φ n + M := by
      exact le_trans hmM (Nat.le_add_left M (φ n))
    have hphi_le_low : φ n ≤ φ n + M - m (φ n + M) := by
      exact (Nat.le_sub_iff_add_le hm_total).2 <| by
        simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using
          add_le_add_left hmM (φ n)
    have hphi_le : φ n ≤ κ n := le_trans hphi_le_low hlow
    exact ⟨hphi_le, hhigh, hEq⟩
  have hκ_tendsto : Tendsto (fun n ↦ x (κ n)) atTop (nhds xBar) := by
    apply Metric.tendsto_atTop.2
    intro ε hε
    have hEventually :
        ∀ j,
          j ≤ M →
            ∃ N, ∀ n ≥ N, dist (x (φ n + j)) xBar < ε := by
      intro j hj
      rcases
          Metric.tendsto_atTop.1
            (hShift j (Nat.le_succ_of_le hj)) ε hε with ⟨N, hN⟩
      exact ⟨N, hN⟩
    choose N hN using hEventually
    let Nfun : ℕ → ℕ := fun j ↦ if hj : j ≤ M then N j hj else 0
    let Nmax : ℕ := (Finset.range (M + 1)).sup Nfun
    refine ⟨Nmax, ?_⟩
    intro n hn
    rcases Nat.exists_eq_add_of_le (hκ_bounds n).1 with ⟨r, hrfl⟩
    have hrM : r ≤ M := by
      have hhigh : φ n + r ≤ φ n + M := by simpa [hrfl] using (hκ_bounds n).2.1
      omega
    have hNle : N r hrM ≤ Nmax := by
      have : Nfun r ≤ Nmax := by
        exact Finset.le_sup (s := Finset.range (M + 1)) (f := Nfun)
          (Finset.mem_range.mpr (Nat.lt_succ_iff.mpr hrM))
      simpa [Nfun, hrM] using this
    simpa [hrfl] using hN r hrM n (le_trans hNle hn)
  have hRefToFxBar :
      Tendsto
        (fun n ↦ nonmonotoneArmijoReferenceValue f x (φ n + M) (m (φ n + M)))
        atTop
        (nhds (f xBar)) := by
    have hEq :
        (fun n ↦ nonmonotoneArmijoReferenceValue f x (φ n + M) (m (φ n + M))) =
          fun n ↦ f (x (κ n)) := by
      funext n
      exact (hκ_bounds n).2.2
    -- The later reference window is attained along a bounded-lag exact shift, so it inherits the
    -- same value limit `f xBar`.
    exact hEq.symm ▸ (hCont.tendsto.comp hκ_tendsto)
  have hcInf_eq : cInf = f xBar := by
    -- The common shifted reference limit is therefore forced to equal the common value limit.
    exact tendsto_nhds_unique (h_reference M (Nat.le_succ M)) hRefToFxBar
  intro j hj
  -- Rewriting the common exact-shift value limit by `cInf = f xBar` closes every shifted branch.
  simpa [hcInf_eq] using hValueToFxBar j hj

/-- Helper for Chapter02 Theorem 2.5.9: once every exact shift `x (φ n + j)` in the memory
block converges to `xBar`, any local lower bound valid for points sufficiently close to `xBar`
upgrades to a uniform correction lower bound on the whole block `[φ n, φ n + M]`. -/
lemma nonmonotoneArmijo_uniformCorrectionLowerBoundOnClusterBlock_of_exactShiftCluster
    {xBar : E} {φ : ℕ → ℕ} {η δ : ℝ}
    (hδ_pos : 0 < δ)
    (hShift :
      ∀ j,
        j ≤ M →
          Tendsto (fun n ↦ x (φ n + j)) atTop (nhds xBar))
    (hLocal :
      ∀ i,
        dist (x i) xBar < δ →
          η ≤ α i * (-inner ℝ (g i) (d i))) :
    ∃ N,
      ∀ n ≥ N,
        ∀ i,
          φ n ≤ i →
          i ≤ φ n + M →
          η ≤ α i * (- inner ℝ (g i) (d i)) := by
  have hEventually :
      ∀ j,
        j ≤ M →
          ∃ N, ∀ n ≥ N, dist (x (φ n + j)) xBar < δ := by
    intro j hj
    rcases Metric.tendsto_atTop.1 (hShift j hj) δ hδ_pos with ⟨N, hN⟩
    refine ⟨N, ?_⟩
    intro n hn
    simpa [Function.comp, dist_comm] using hN n hn
  choose N hN using hEventually
  let Nfun : ℕ → ℕ := fun j ↦ if hj : j ≤ M then N j hj else 0
  let Nmax : ℕ := (Finset.range (M + 1)).sup Nfun
  refine ⟨Nmax, ?_⟩
  intro n hn i hφi hiM
  rcases Nat.exists_eq_add_of_le hφi with ⟨j, rfl⟩
  have hjM : j ≤ M := by
    omega
  have hNle : N j hjM ≤ Nmax := by
    have : Nfun j ≤ Nmax := by
      exact Finset.le_sup (s := Finset.range (M + 1)) (f := Nfun)
        (Finset.mem_range.mpr (Nat.lt_succ_iff.mpr hjM))
    simpa [Nfun, hjM] using this
  -- Every exact index in the block is one of the finitely many fixed shifts `φ n + j`.
  exact hLocal (φ n + j) (hN j hjM n (le_trans hNle hn))

/-- Helper for Chapter02 Theorem 2.5.9: in the nonstationary contradiction branch, keep the
concrete bounded-lag selector `ψ` visible long enough to transport its small-correction data onto
an extracted cluster branch before asking for a uniform correction lower bound on the exact memory
block `[φ n, φ n + M]`. -/
lemma nonmonotoneArmijo_uniformCorrectionLowerBoundOnClusterBlock_nearNonstationaryClusterPoint
    {grad : E → E} {xBar : E} {φ : ℕ → ℕ}
    (h_compact : IsCompact (initialSublevelSet f (x 0)))
    (h_hasGradient :
      ∀ y ∈ initialSublevelSet f (x 0), HasGradientVectorAt f (grad y) y)
    (h_mem : ∀ k, x k ∈ initialSublevelSet f (x 0))
    (h_iterateGradient_eq : ∀ k, g k = grad (x k))
    (hc1 : 0 < c1) (hc2 : 0 < c2)
    (h_descent :
      ∀ k,
        x k ∈ initialSublevelSet f (x 0) →
          inner ℝ (g k) (d k) ≤ -c1 * ‖g k‖ ^ (2 : ℕ))
    (h_dir_bound :
      ∀ k,
        x k ∈ initialSublevelSet f (x 0) →
          ‖d k‖ ≤ c2 * ‖g k‖)
    (h_lineSearch : IsNonmonotoneArmijoLineSearch f x g d α τ σ γ M m exp)
    (h_gradUniform : UniformContinuousOn grad (initialSublevelSet f (x 0)))
    (hxBar_mem : xBar ∈ initialSublevelSet f (x 0))
    (hφ : StrictMono φ)
    (h_tendsto : Tendsto (x ∘ φ) atTop (nhds xBar))
    (hgrad_ne : grad xBar ≠ 0) :
    ∃ η > 0, ∃ ν : ℕ → ℕ, StrictMono ν ∧ ∃ N,
      ∀ n ≥ N,
        ∀ i,
          φ (ν n) ≤ i →
          i ≤ φ (ν n) + M →
          η ≤ α i * (- inner ℝ (g i) (d i)) := by
  -- Route correction: after moving this lemma below the exact-shift transport helpers, keep the
  -- selector-visible branch data canonical and reduce the remaining hole to the fixed-acceptance
  -- plus exact-shift-value frontier instead of re-proving transport infrastructure locally.
  have hExtractedShiftConvergence :
      ∃ ν : ℕ → ℕ,
        StrictMono ν ∧
          Tendsto (fun n ↦ x (φ (ν n))) atTop (nhds xBar) ∧
            ∀ j, j ≤ 2 * M + 2 → ∃ yj, Tendsto (fun n ↦ x (φ (ν n) + j)) atTop (nhds yj) := by
    -- Compactness already packages one extracted branch for every exact shift needed by the
    -- later finite-offset transport, including the extra canonical-attainer `+ 1` endpoint.
    exact
      nonmonotoneArmijo_exactShiftCluster_hasCommonConvergentSubseq
        (f := f) (x := x) (J := 2 * M + 2) h_compact h_mem h_tendsto
  rcases hExtractedShiftConvergence with ⟨ν0, hν0, hBase0, hShift0⟩
  have hLocalCorrection :
      ∃ η > 0, ∃ δ > 0,
        ∀ i,
          dist (x i) xBar < δ →
            η ≤ α i * (- inner ℝ (g i) (d i)) := by
    have hFixedAcceptance :
        ∃ hbar : ℕ, ∃ δ > 0,
          ∀ i,
            dist (x i) xBar < δ →
              nonmonotoneArmijoAcceptsAtExponent f x g d τ σ γ m i hbar := by
      -- The fixed accepted exponent is the local source-side input near the nonstationary
      -- cluster point `xBar`.
      exact
        nonmonotoneArmijo_fixedAcceptance_nearNonstationaryPoint
          (f := f)
          (x := x)
          (g := g)
          (d := d)
          (α := α)
          (τ := τ)
          (σ := σ)
          (γ := γ)
          (c1 := c1)
          (c2 := c2)
          (M := M)
          (m := m)
          (exp := exp)
          (grad := grad)
          (xBar := xBar)
          h_compact
          h_mem
          h_iterateGradient_eq
          hc1
          hc2
          h_descent
          h_dir_bound
          h_lineSearch
          h_hasGradient
          h_gradUniform
          hxBar_mem
          hgrad_ne
    -- The accepted-exponent bound converts immediately into the positive correction lower bound
    -- used in the final contradiction.
    exact
      nonmonotoneArmijo_localCorrectionLowerBound_of_fixedAcceptance
        (f := f)
        (x := x)
        (g := g)
        (d := d)
        (α := α)
        (τ := τ)
        (σ := σ)
        (γ := γ)
        (c1 := c1)
        (M := M)
        (m := m)
        (exp := exp)
        (grad := grad)
        (xBar := xBar)
        h_mem
        h_iterateGradient_eq
        hc1
        h_descent
        h_lineSearch
        h_gradUniform
        hxBar_mem
        hgrad_ne
        hFixedAcceptance
  have hCore :
      ∃ η > 0, ∃ δ > 0, ∃ ν : ℕ → ℕ,
        StrictMono ν ∧
          (∀ i,
            dist (x i) xBar < δ →
              η ≤ α i * (- inner ℝ (g i) (d i))) ∧
          (∀ j,
            j ≤ M →
              Tendsto (fun n ↦ x (φ (ν n) + j)) atTop (nhds xBar)) := by
    rcases hLocalCorrection with ⟨η, hη_pos, δ, hδ_pos, hLocal⟩
    have hShiftToBar :
        ∃ ν : ℕ → ℕ,
          StrictMono ν ∧
            ∀ j,
              j ≤ M →
                Tendsto (fun n ↦ x (φ (ν n) + j)) atTop (nhds xBar) := by
      have hφν0 : StrictMono (fun n ↦ φ (ν0 n)) := by
        intro a b hab
        exact hφ (hν0 hab)
      have h_reference_step :
          ∀ k,
            nonmonotoneArmijoReferenceValue f x (k + 1) (m (k + 1)) ≤
              nonmonotoneArmijoReferenceValue f x k (m k) := by
        intro k
        have hk_mem : x k ∈ initialSublevelSet f (x 0) := h_mem k
        have hAccepts :
            nonmonotoneArmijoAcceptsAtExponent f x g d τ σ γ m k (exp k) :=
          h_lineSearch.acceptsAtExponent k
        rw [nonmonotoneArmijoAcceptsAtExponent_iff] at hAccepts
        have hInner_nonpos : inner ℝ (g k) (d k) ≤ 0 := by
          have hNeg_nonpos : -c1 * ‖g k‖ ^ (2 : ℕ) ≤ 0 := by
            nlinarith [hc1, sq_nonneg ‖g k‖]
          exact le_trans (h_descent k hk_mem) hNeg_nonpos
        have hStep_nonneg : 0 ≤ nonmonotoneArmijoStep τ σ (exp k) := by
          have hSigma_pos : 0 < σ := h_lineSearch.sigma_mem_Ioo.1
          exact le_of_lt <| mul_pos (pow_pos hSigma_pos _) h_lineSearch.tau_pos
        have hCorrection_nonpos :
            γ * nonmonotoneArmijoStep τ σ (exp k) * inner ℝ (g k) (d k) ≤ 0 := by
          have hGamma_nonneg : 0 ≤ γ := le_of_lt h_lineSearch.gamma_mem_Ioo.1
          exact mul_nonpos_of_nonneg_of_nonpos
            (mul_nonneg hGamma_nonneg hStep_nonneg) hInner_nonpos
        rw [nonmonotoneArmijoReferenceValue_eq]
        apply Finset.sup'_le
        intro j hj
        rcases mem_nonmonotoneArmijoWindow.mp hj with ⟨hjk, hjm⟩
        cases j with
        | zero =>
            -- The newest iterate is controlled by the accepted sufficient-decrease inequality.
            calc
              f (x (k + 1)) = f (x k + nonmonotoneArmijoStep τ σ (exp k) • d k) := by
                rw [h_lineSearch.update k, h_lineSearch.alpha_eq k]
              _ ≤
                  nonmonotoneArmijoReferenceValue f x k (m k) +
                    γ * nonmonotoneArmijoStep τ σ (exp k) * inner ℝ (g k) (d k) :=
                hAccepts
              _ ≤ nonmonotoneArmijoReferenceValue f x k (m k) := by
                linarith
        | succ j =>
            -- Older entries in the new window were already present in the previous window.
            have hjk' : j ≤ k := Nat.succ_le_succ_iff.mp hjk
            have hjm' : j ≤ m k := by
              have hm_step : m (k + 1) ≤ m k + 1 := by
                exact le_trans (h_lineSearch.m_step k) (Nat.min_le_left _ _)
              exact Nat.succ_le_succ_iff.mp (le_trans hjm hm_step)
            have hj_mem : j ∈ nonmonotoneArmijoWindow k (m k) :=
              (mem_nonmonotoneArmijoWindow).2 ⟨hjk', hjm'⟩
            have hOld_le :
                f (x (k - j)) ≤ nonmonotoneArmijoReferenceValue f x k (m k) := by
              rw [nonmonotoneArmijoReferenceValue_eq]
              exact
                Finset.le_sup'
                  (s := nonmonotoneArmijoWindow k (m k))
                  (f := fun i ↦ f (x (k - i))) hj_mem
            simpa [Nat.succ_sub_succ_eq_sub] using hOld_le
      obtain ⟨cInf, h_reference_tendsto⟩ :=
        nonmonotoneArmijo_reference_value_converges
          (f := f)
          (x := x)
          (m := m)
          h_compact
          (fun y hy ↦ ⟨grad y, h_hasGradient y hy⟩)
          h_mem
          h_reference_step
      have h_reference_shifted :
          ∀ j,
            j ≤ M + 1 →
              Tendsto
                (fun n ↦ nonmonotoneArmijoReferenceValue f x (φ (ν0 n) + j) (m (φ (ν0 n) + j)))
                atTop
                (nhds cInf) := by
        intro j hj
        -- The extracted branch `φ ∘ ν0` inherits the same fixed-shift reference limits.
        exact
          nonmonotoneArmijo_referenceShiftedTendstoAlongCluster
            (f := f)
            (x := x)
            (m := m)
            h_reference_tendsto
            hφν0
            j
      have hCanonicalSelector :
          ∃ ψ : ℕ → ℕ,
            (∀ k, k ≤ ψ k ∧ ψ k ≤ k + M) ∧
              Tendsto
                (fun k ↦ α (ψ k) * (- inner ℝ (g (ψ k)) (d (ψ k))))
                atTop
                (nhds 0) ∧
              ∀ k,
                nonmonotoneArmijoReferenceValue f x (k + M + 1) (m (k + M + 1)) =
                  f (x (ψ k + 1)) := by
        -- Keep the canonical drop-selector visible so the later reference attainer is never
        -- separated from the same-branch small-correction data.
        exact
          nonmonotoneArmijo_smallCorrectionSelector_tendsto_zero_withReferenceAttainer
            (f := f)
            (x := x)
            (g := g)
            (d := d)
            (α := α)
            (τ := τ)
            (σ := σ)
            (γ := γ)
            (c1 := c1)
            (M := M)
            (m := m)
            (exp := exp)
            h_mem
            hc1
            h_descent
            h_reference_step
            h_reference_tendsto
            h_lineSearch
      have h_value_shifted :
          ∀ j,
            j ≤ M + 1 →
              Tendsto (fun n ↦ f (x (φ (ν0 n) + j))) atTop (nhds cInf) := by
        -- The scalar bridge is the only remaining missing normalization step on the extracted
        -- branch `φ ∘ ν0`.
        exact
          nonmonotoneArmijo_exactShiftValue_tendsto_referenceLimit_of_shiftLimitsAndSelectorCorrections
            (f := f)
            (x := x)
            (g := g)
            (d := d)
            (α := α)
            (τ := τ)
            (σ := σ)
            (γ := γ)
            (c1 := c1)
            (c2 := c2)
            (M := M)
            (m := m)
            (exp := exp)
            (grad := grad)
            h_compact
            h_hasGradient
            h_mem
            hc1
            hc2
            h_descent
            h_dir_bound
            h_lineSearch
            h_reference_tendsto
            hφν0
            hShift0
            hCanonicalSelector
      -- The exact correction, exact gap, and exact cluster transports now all run on the same
      -- extracted branch `φ ∘ ν0`.
      exact
        ⟨ν0, hν0,
          nonmonotoneArmijo_exactShiftCluster_tendsto_to_xBar_of_valueLimitsOnBranch
            (f := f)
            (x := x)
            (g := g)
            (d := d)
            (α := α)
            (τ := τ)
            (σ := σ)
            (γ := γ)
            (c1 := c1)
            (c2 := c2)
            (M := M)
            (m := m)
            (exp := exp)
            h_mem
            hc1
            hc2
            h_descent
            h_dir_bound
            h_lineSearch
            hBase0
            (fun j hj ↦ h_reference_shifted j (Nat.le_succ_of_le hj))
            h_value_shifted⟩
    rcases hShiftToBar with ⟨ν, hν, hShiftToBar⟩
    exact ⟨η, hη_pos, δ, hδ_pos, ν, hν, hLocal, hShiftToBar⟩
  rcases hCore with ⟨η, hη_pos, δ, hδ_pos, ν, hν, hLocal, hShiftToBar⟩
  have hEventually :
      ∀ j,
        j ≤ M →
          ∃ N, ∀ n ≥ N, dist (x (φ (ν n) + j)) xBar < δ := by
    intro j hj
    rcases Metric.tendsto_atTop.1 (hShiftToBar j hj) δ hδ_pos with ⟨N, hN⟩
    refine ⟨N, ?_⟩
    intro n hn
    simpa [Function.comp, dist_comm] using hN n hn
  choose N hN using hEventually
  let Nfun : ℕ → ℕ := fun j ↦ if hj : j ≤ M then N j hj else 0
  let Nmax : ℕ := (Finset.range (M + 1)).sup Nfun
  refine ⟨η, hη_pos, ν, hν, Nmax, ?_⟩
  intro n hn i hφi hiM
  rcases Nat.exists_eq_add_of_le hφi with ⟨j, rfl⟩
  have hjM : j ≤ M := by
    omega
  have hNle : N j hjM ≤ Nmax := by
    have : Nfun j ≤ Nmax := by
      exact Finset.le_sup (s := Finset.range (M + 1)) (f := Nfun)
        (Finset.mem_range.mpr (Nat.lt_succ_iff.mpr hjM))
    simpa [Nfun, hjM] using this
  -- Every exact index in the extracted block is one of the finitely many fixed shifts
  -- `φ (ν n) + j`, so the local correction lower bound applies there for large `n`.
  exact hLocal (φ (ν n) + j) (hN j hjM n (le_trans hNle hn))

/-- Chapter02 Theorem 2.5.9 (2): under the hypotheses of `(1)`, every subsequential
limit `xBar` of the iterate sequence `x` is a stationary point of `f` in the chapter's
canonical derivative-zero sense `IsStationaryPoint f xBar`. Besides the pointwise
gradient-vector witnesses on `initialSublevelSet f (x 0)`, the source-faithful convergence
argument uses a uniformly continuous gradient field `grad` on this compact initial sublevel
set, while the nonmonotone Armijo run is recorded using the explicit iterate-gradient data `g`. -/
theorem nonmonotoneArmijoLineSearch_accumulationPoint_stationary
    (grad : E → E)
    (h_compact : IsCompact (initialSublevelSet f (x 0)))
    (h_hasGradient :
      ∀ y ∈ initialSublevelSet f (x 0), HasGradientVectorAt f (grad y) y)
    (h_iterateGradient :
      ∀ k,
        x k ∈ initialSublevelSet f (x 0) →
          HasGradientVectorAt f (g k) (x k))
    (hc1 : 0 < c1) (hc2 : 0 < c2)
    (h_descent :
      ∀ k,
        x k ∈ initialSublevelSet f (x 0) →
          inner ℝ (g k) (d k) ≤ -c1 * ‖g k‖ ^ (2 : ℕ))
    (h_dir_bound :
      ∀ k,
        x k ∈ initialSublevelSet f (x 0) →
          ‖d k‖ ≤ c2 * ‖g k‖)
    (h_lineSearch : IsNonmonotoneArmijoLineSearch f x g d α τ σ γ M m exp)
    {xBar : E} {φ : ℕ → ℕ}
    (h_gradUniform : UniformContinuousOn grad (initialSublevelSet f (x 0)))
    (hφ : StrictMono φ)
    (h_tendsto : Tendsto (x ∘ φ) atTop (nhds xBar)) :
    IsStationaryPoint f xBar := by
  have h_mem :
      ∀ k, x k ∈ initialSublevelSet f (x 0) := by
    intro k
    exact
      nonmonotoneArmijoLineSearch_iterates_mem_initialSublevelSet
        (f := f)
        (x := x)
        (g := g)
        (d := d)
        (α := α)
        (τ := τ)
        (σ := σ)
        (γ := γ)
        (c1 := c1)
        (M := M)
        (m := m)
        (exp := exp)
        hc1
        h_descent
        h_lineSearch
        k
  have hxBar_mem : xBar ∈ initialSublevelSet f (x 0) := by
    -- The compact initial sublevel set is closed, so the subsequential limit stays inside it.
    exact h_compact.isClosed.mem_of_tendsto h_tendsto <|
      Eventually.of_forall fun n ↦ h_mem (φ n)
  by_cases h_zero : ∃ k, g k = 0
  · rcases h_zero with ⟨k0, hk0⟩
    exact nonmonotoneArmijo_stationary_of_zero_iterate_gradient
      (f := f) (x := x) (g := g) (d := d) (α := α) (τ := τ) (σ := σ) (γ := γ)
      (c2 := c2) (M := M) (m := m) (exp := exp)
      h_mem h_iterateGradient h_dir_bound h_lineSearch hφ h_tendsto hk0
  · have h_nonzero : ∀ k, g k ≠ 0 := by
      simpa [not_exists] using h_zero
    have h_reference_step :
        ∀ k,
          nonmonotoneArmijoReferenceValue f x (k + 1) (m (k + 1)) ≤
            nonmonotoneArmijoReferenceValue f x k (m k) := by
      intro k
      have hk_mem : x k ∈ initialSublevelSet f (x 0) := h_mem k
      have hAccepts : nonmonotoneArmijoAcceptsAtExponent f x g d τ σ γ m k (exp k) :=
        h_lineSearch.acceptsAtExponent k
      rw [nonmonotoneArmijoAcceptsAtExponent_iff] at hAccepts
      have hInner_nonpos : inner ℝ (g k) (d k) ≤ 0 := by
        have hNeg_nonpos : -c1 * ‖g k‖ ^ (2 : ℕ) ≤ 0 := by
          nlinarith [hc1, sq_nonneg ‖g k‖]
        exact le_trans (h_descent k hk_mem) hNeg_nonpos
      have hStep_nonneg : 0 ≤ nonmonotoneArmijoStep τ σ (exp k) := by
        have hSigma_pos : 0 < σ := h_lineSearch.sigma_mem_Ioo.1
        exact le_of_lt <| mul_pos (pow_pos hSigma_pos _) h_lineSearch.tau_pos
      have hCorrection_nonpos :
          γ * nonmonotoneArmijoStep τ σ (exp k) * inner ℝ (g k) (d k) ≤ 0 := by
        have hGamma_nonneg : 0 ≤ γ := le_of_lt h_lineSearch.gamma_mem_Ioo.1
        exact mul_nonpos_of_nonneg_of_nonpos
          (mul_nonneg hGamma_nonneg hStep_nonneg) hInner_nonpos
      rw [nonmonotoneArmijoReferenceValue_eq]
      apply Finset.sup'_le
      intro j hj
      rcases mem_nonmonotoneArmijoWindow.mp hj with ⟨hjk, hjm⟩
      cases j with
      | zero =>
          -- The newest iterate is controlled by the accepted sufficient-decrease inequality.
          calc
            f (x (k + 1)) = f (x k + nonmonotoneArmijoStep τ σ (exp k) • d k) := by
              rw [h_lineSearch.update k, h_lineSearch.alpha_eq k]
            _ ≤
                nonmonotoneArmijoReferenceValue f x k (m k) +
                  γ * nonmonotoneArmijoStep τ σ (exp k) * inner ℝ (g k) (d k) :=
              hAccepts
            _ ≤ nonmonotoneArmijoReferenceValue f x k (m k) := by
              linarith
      | succ j =>
          -- Older values in the new window already appear in the previous window.
          have hjk' : j ≤ k := Nat.succ_le_succ_iff.mp hjk
          have hjm' : j ≤ m k := by
            have hm_step : m (k + 1) ≤ m k + 1 := by
              exact le_trans (h_lineSearch.m_step k) (Nat.min_le_left _ _)
            exact Nat.succ_le_succ_iff.mp (le_trans hjm hm_step)
          have hj_mem : j ∈ nonmonotoneArmijoWindow k (m k) :=
            (mem_nonmonotoneArmijoWindow).2 ⟨hjk', hjm'⟩
          have hOld_le :
              f (x (k - j)) ≤ nonmonotoneArmijoReferenceValue f x k (m k) := by
            rw [nonmonotoneArmijoReferenceValue_eq]
            exact
              Finset.le_sup'
                (s := nonmonotoneArmijoWindow k (m k))
                (f := fun i ↦ f (x (k - i))) hj_mem
          simpa [Nat.succ_sub_succ_eq_sub] using hOld_le
    have h_reference_argmax :
        ∀ k,
          ∃ ell,
            k - m k ≤ ell ∧
              ell ≤ k ∧
                nonmonotoneArmijoReferenceValue f x k (m k) = f (x ell) := by
      intro k
      exact nonmonotoneArmijo_reference_argmax
        (f := f) (x := x) (m := m) k
    have h_reference_tendsto :
        ∃ cInf : ℝ,
          Tendsto (fun k ↦ nonmonotoneArmijoReferenceValue f x k (m k)) atTop (nhds cInf) := by
      exact nonmonotoneArmijo_reference_value_converges
        (f := f) (x := x) (m := m)
        h_compact
        (fun y hy ↦ ⟨grad y, h_hasGradient y hy⟩)
        h_mem h_reference_step
    have h_iterateGradient_eq :
        ∀ k, g k = grad (x k) := by
      intro k
      have hk_mem : x k ∈ initialSublevelSet f (x 0) := h_mem k
      have hRecorded := h_iterateGradient k hk_mem
      have hAmbient := h_hasGradient (x k) hk_mem
      have hDualEq :
          InnerProductSpace.toDualMap ℝ E (g k) =
            InnerProductSpace.toDualMap ℝ E (grad (x k)) := by
        exact hRecorded.hasFDerivAt.unique hAmbient.hasFDerivAt
      exact (InnerProductSpace.toDualMap ℝ E).injective hDualEq
    have h_reference_drop :
        ∀ {η : ℝ} {k : ℕ},
          (∀ i,
            k ≤ i →
            i ≤ k + M →
            η ≤ α i * (- inner ℝ (g i) (d i))) →
          nonmonotoneArmijoReferenceValue f x (k + M + 1) (m (k + M + 1)) ≤
            nonmonotoneArmijoReferenceValue f x k (m k) - γ * η := by
      intro η k hcorr
      -- The new blockwise drop lemma packages the finite-memory part of the contradiction.
      exact nonmonotoneArmijo_referenceDrop_ofUniformCorrectionLowerBound
        (f := f) (x := x) (g := g) (d := d) (α := α) (τ := τ) (σ := σ) (γ := γ)
        (M := M) (m := m) (exp := exp)
        h_reference_step h_lineSearch hcorr
    have h_nonstationaryNeighborhood :
        grad xBar ≠ 0 →
          ∃ ε > 0, ∃ δ > 0,
            ∀ y ∈ initialSublevelSet f (x 0), dist y xBar < δ → ε ≤ ‖grad y‖ := by
      intro hgrad_ne
      -- The uniform continuity hypothesis turns a nonzero limit gradient into a uniform
      -- positive lower bound on nearby gradient norms inside the compact sublevel set.
      exact nonmonotoneArmijo_gradientNormLowerBoundNearNonstationaryPoint
        (f := f) (x := x) (grad := grad) h_gradUniform hxBar_mem hgrad_ne
    obtain ⟨cInf, h_reference_tendsto⟩ := h_reference_tendsto
    have h_reference_shifted :
        ∀ j : ℕ,
          Tendsto
            (fun n ↦ nonmonotoneArmijoReferenceValue f x (φ n + j) (m (φ n + j)))
            atTop (nhds cInf) := by
      intro j
      -- Package the fixed-offset reference limits before the final finite-memory contradiction.
      exact nonmonotoneArmijo_referenceShiftedTendstoAlongCluster
        (f := f) (x := x) (m := m) h_reference_tendsto hφ j
    have h_reference_start :
        Tendsto
          (fun n ↦ nonmonotoneArmijoReferenceValue f x (φ n) (m (φ n)))
          atTop (nhds cInf) :=
      h_reference_shifted 0
    have h_reference_afterBlock :
        Tendsto
          (fun n ↦ nonmonotoneArmijoReferenceValue f x (φ n + (M + 1)) (m (φ n + (M + 1))))
          atTop (nhds cInf) :=
      h_reference_shifted (M + 1)
    by_contra hgrad_ne
    have hgamma_pos : 0 < γ := h_lineSearch.gamma_mem_Ioo.1
    have h_one_sub_gamma_pos : 0 < 1 - γ := by
      nlinarith [h_lineSearch.gamma_mem_Ioo.2]
    have hgrad_nonzero : grad xBar ≠ 0 := by
      intro hgrad_zero
      apply hgrad_ne
      -- Rewriting the ambient gradient witness with `grad xBar = 0` closes the theorem.
      simpa [HasGradientVectorAt, IsStationaryPoint, hgrad_zero] using
        h_hasGradient xBar hxBar_mem
    obtain ⟨η, hη_pos, ν, hν, Nη, hη_block⟩ :=
      nonmonotoneArmijo_uniformCorrectionLowerBoundOnClusterBlock_nearNonstationaryClusterPoint
        (f := f)
        (x := x)
        (g := g)
        (d := d)
        (α := α)
        (τ := τ)
        (σ := σ)
        (γ := γ)
        (c1 := c1)
        (c2 := c2)
        (M := M)
        (m := m)
        (exp := exp)
        (grad := grad)
        (xBar := xBar)
        h_compact
        h_hasGradient
        h_mem
        h_iterateGradient_eq
        hc1
        hc2
        h_descent
        h_dir_bound
        h_lineSearch
        h_gradUniform
        hxBar_mem
        hφ
        h_tendsto
        hgrad_nonzero
    have h_drop_along_cluster :
        ∀ᶠ n in atTop,
          nonmonotoneArmijoReferenceValue f x (φ (ν n) + (M + 1)) (m (φ (ν n) + (M + 1))) ≤
            nonmonotoneArmijoReferenceValue f x (φ (ν n)) (m (φ (ν n))) - γ * η := by
      filter_upwards [Filter.eventually_ge_atTop Nη] with n hn
      exact h_reference_drop (k := φ (ν n)) (hη_block n hn)
    have h_reference_start_extracted :
        Tendsto
          (fun n ↦ nonmonotoneArmijoReferenceValue f x (φ (ν n)) (m (φ (ν n))))
          atTop
          (nhds cInf) := by
      -- Compose the original cluster-branch reference limit with the extracted strict-mono
      -- subsequence `ν`.
      exact h_reference_start.comp hν.tendsto_atTop
    have h_reference_afterBlock_extracted :
        Tendsto
          (fun n ↦ nonmonotoneArmijoReferenceValue f x (φ (ν n) + (M + 1))
            (m (φ (ν n) + (M + 1))))
          atTop
          (nhds cInf) := by
      -- The same composition transports the after-block reference limit to `φ ∘ ν`.
      exact h_reference_afterBlock.comp hν.tendsto_atTop
    have h_reference_gap_tendsto :
        Tendsto
          (fun n ↦
            nonmonotoneArmijoReferenceValue f x (φ (ν n) + (M + 1)) (m (φ (ν n) + (M + 1))) -
              nonmonotoneArmijoReferenceValue f x (φ (ν n)) (m (φ (ν n))))
          atTop
          (nhds 0) := by
      -- The start and after-block reference branches still share the same limit after extraction.
      simpa using h_reference_afterBlock_extracted.sub h_reference_start_extracted
    have hγη_pos : 0 < γ * η := by
      positivity
    obtain ⟨Ngap, hNgap⟩ := Metric.tendsto_atTop.1 h_reference_gap_tendsto
      (γ * η / 2) (by positivity)
    obtain ⟨Ndrop, hNdrop⟩ := Filter.eventually_atTop.1 h_drop_along_cluster
    let N : ℕ := max Ngap Ndrop
    have h_small_gap :
        dist
          (nonmonotoneArmijoReferenceValue f x (φ (ν N) + (M + 1)) (m (φ (ν N) + (M + 1))) -
            nonmonotoneArmijoReferenceValue f x (φ (ν N)) (m (φ (ν N))))
          0 < γ * η / 2 := by
      exact hNgap N (le_max_left _ _)
    have h_drop_gap :
        nonmonotoneArmijoReferenceValue f x (φ (ν N) + (M + 1)) (m (φ (ν N) + (M + 1))) -
            nonmonotoneArmijoReferenceValue f x (φ (ν N)) (m (φ (ν N))) ≤
          -γ * η := by
      have hdropN := hNdrop N (le_max_right _ _)
      linarith
    have h_large_gap :
        γ * η ≤
          dist
            (nonmonotoneArmijoReferenceValue f x (φ (ν N) + (M + 1)) (m (φ (ν N) + (M + 1))) -
              nonmonotoneArmijoReferenceValue f x (φ (ν N)) (m (φ (ν N))))
            0 := by
      have hneg :
          nonmonotoneArmijoReferenceValue f x (φ (ν N) + (M + 1)) (m (φ (ν N) + (M + 1))) -
              nonmonotoneArmijoReferenceValue f x (φ (ν N)) (m (φ (ν N))) ≤
            0 := le_trans h_drop_gap (by nlinarith [hgamma_pos, hη_pos])
      have habs :
          γ * η ≤
            abs (
              nonmonotoneArmijoReferenceValue f x (φ (ν N) + (M + 1)) (m (φ (ν N) + (M + 1))) -
                nonmonotoneArmijoReferenceValue f x (φ (ν N)) (m (φ (ν N)))
            ) := by
        rw [abs_of_nonpos hneg]
        nlinarith [h_drop_gap]
      simpa [Real.dist_eq] using habs
    have h_half_large_gap :
        γ * η / 2 ≤
          dist
            (nonmonotoneArmijoReferenceValue f x (φ (ν N) + (M + 1)) (m (φ (ν N) + (M + 1))) -
              nonmonotoneArmijoReferenceValue f x (φ (ν N)) (m (φ (ν N))))
            0 := by
      nlinarith [h_large_gap, hγη_pos]
    exact (not_le_of_gt h_small_gap) h_half_large_gap

end
