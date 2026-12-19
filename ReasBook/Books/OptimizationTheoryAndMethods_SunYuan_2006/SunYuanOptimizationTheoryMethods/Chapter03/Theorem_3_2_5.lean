/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter01.Theorem_1_3_19
import SunYuanOptimizationTheoryMethods.Chapter01.Theorem_1_4_4
import SunYuanOptimizationTheoryMethods.Chapter03.Algorithm_3_2_3
import SunYuanOptimizationTheoryMethods.Chapter03.Definition_3_5_1
import SunYuanOptimizationTheoryMethods.Chapter03.Theorem_3_1_7
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Convex.Extrema
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Mathlib.Order.Filter.Extr
import Mathlib.Topology.Algebra.InfiniteSum.Real

noncomputable section

open Filter
open scoped Gradient
open scoped RealInnerProductSpace
open scoped Topology

section NewtonMethod

variable {n : ℕ}

local notation "Point" => EuclideanSpace ℝ (Fin n)

-- Domain sampling:
-- * source-facing owner in this file: the thin bridge predicate `IsNewtonLineSearchSequence`
--   together with the active-step decrease condition `SatisfiesNewtonLineSearchDecrease`,
--   matching the book's wording "the line search employed satisfies (3.2.13)";
-- * exact-line-search bridge owner: `NewtonMethodWithLineSearch` from `Algorithm_3_2_3`;
-- * source-facing lower-level-set Hessian hypotheses:
--   `HasLowerLevelHessianLowerBound Set.univ f A.x0 m` and
--   `HasLowerLevelHessianUpperBound Set.univ f A.x0 M` from `Theorem_1_3_19`,
--   matching the source theorem's full anchored level set `L(x0) = {x | f x ≤ f x0}`
-- * core/canonical convex-analysis owners for the uniqueness conclusion:
--   `StrongConvexOn` / `StrictConvexOn`
-- * bridge already available upstream: Chapter 1 relates Hessian lower bounds on convex sets to
--   those canonical convexity owners.
-- * the whole-sequence textbook reading is expressed through the thin run-semantics predicates
--   `IsFiniteNewtonLineSearchSequence` and `NewtonLineSearchDoesNotTerminate`, while
--   exact-line-search data remain available in `Algorithm_3_2_3` as a stronger imported owner.

variable {f : (EuclideanSpace ℝ (Fin n)) → ℝ}

/-- A Newton run with line search in the source sense consists of a tolerance `ε`, initial point
`x0`, iterates `x`, explicit gradients `g`, Newton directions `d`, step sizes `α`, and Hessians
`G` satisfying the Newton gradient/Hessian/update clauses at every active stage `ε < ‖g k‖`.
Unlike `NewtonMethodWithLineSearch`, this owner does not hardcode exact line search; the source
condition `(3.2.13)` is kept separate. -/
def IsNewtonLineSearchSequence
    (f : Point → ℝ) (ε : ℝ) (x0 : Point) (x g d : ℕ → Point)
    (α : ℕ → ℝ) (G : ℕ → Point →L[ℝ] Point) : Prop :=
  0 ≤ ε ∧
    x 0 = x0 ∧
    (∀ k : ℕ, HasGradientAt f (g k) (x k)) ∧
    (∀ k : ℕ, ε < ‖g k‖ → HasFDerivAt (∇ f) (G k) (x k)) ∧
    (∀ k : ℕ, ε < ‖g k‖ → G k (d k) = -g k) ∧
    ∀ k : ℕ, ε < ‖g k‖ → x (k + 1) = x k + α k • d k

/-- Unfolding `IsNewtonLineSearchSequence` gives the source-facing Newton gradient/Hessian/update
data without any exact-line-search owner. -/
theorem isNewtonLineSearchSequence_iff
    (f : Point → ℝ) (ε : ℝ) (x0 : Point) (x g d : ℕ → Point)
    (α : ℕ → ℝ) (G : ℕ → Point →L[ℝ] Point) :
    IsNewtonLineSearchSequence f ε x0 x g d α G ↔
      0 ≤ ε ∧
        x 0 = x0 ∧
        (∀ k : ℕ, HasGradientAt f (g k) (x k)) ∧
        (∀ k : ℕ, ε < ‖g k‖ → HasFDerivAt (∇ f) (G k) (x k)) ∧
        (∀ k : ℕ, ε < ‖g k‖ → G k (d k) = -g k) ∧
        ∀ k : ℕ, ε < ‖g k‖ → x (k + 1) = x k + α k • d k :=
  Iff.rfl

/-- Along a source-facing Newton line-search sequence, the recorded gradient agrees with the
canonical gradient of `f` at each iterate. -/
theorem IsNewtonLineSearchSequence.gradient_eq
    {ε : ℝ} {x0 : Point} {x g d : ℕ → Point} {α : ℕ → ℝ}
    {G : ℕ → Point →L[ℝ] Point}
    (hSeq : IsNewtonLineSearchSequence f ε x0 x g d α G) (k : ℕ) :
    ∇ f (x k) = g k := by
  rcases hSeq with ⟨_, _, hGrad, _, _, _⟩
  simpa using (hGrad k).gradient

/-- Helper for Chapter03 Theorem 3.2.5: if the Newton gradients do not tend to `0`, then some
positive lower bound on their norms appears frequently. -/
private lemma frequently_gradientNorm_ge_of_not_tendsto_zero
    {x : ℕ → Point}
    (hNot : ¬ Tendsto ((∇ f) ∘ x) atTop (nhds 0)) :
    ∃ ε > 0, ∃ᶠ k : ℕ in atTop, ε ≤ ‖∇ f (x k)‖ := by
  -- Failure of vector convergence to `0` forces failure of norm convergence to `0`.
  have hNotNorm :
      ¬ Tendsto (fun k : ℕ ↦ ‖∇ f (x k)‖) atTop (nhds (0 : ℝ)) := by
    intro hNorm
    apply hNot
    exact tendsto_zero_iff_norm_tendsto_zero.mpr hNorm
  rw [Metric.tendsto_nhds] at hNotNorm
  push_neg at hNotNorm
  rcases hNotNorm with ⟨ε, hε, hFreq⟩
  refine ⟨ε, hε, ?_⟩
  exact hFreq.mono fun k hk ↦ by
    simpa [Real.dist_eq, abs_of_nonneg (norm_nonneg _)] using hk

/-- The stop test attached to source-facing Newton line-search data is the textbook condition
`‖g k‖ ≤ ε`. -/
def NewtonLineSearchTerminatedAt
    (ε : ℝ) (g : ℕ → Point) (k : ℕ) : Prop :=
  ‖g k‖ ≤ ε

/-- Unfolding the source-facing stop test recovers the gradient-norm inequality `‖g k‖ ≤ ε`. -/
theorem newtonLineSearchTerminatedAt_iff
    (ε : ℝ) (g : ℕ → Point) (k : ℕ) :
    NewtonLineSearchTerminatedAt ε g k ↔ ‖g k‖ ≤ ε :=
  Iff.rfl

/-- The source whole-sequence finite-run semantics: there is a first stop-test index `k`, and the
iterate sequence is constant from that generated terminal iterate onward. -/
def IsFiniteNewtonLineSearchSequence
    (ε : ℝ) (x g : ℕ → Point) : Prop :=
  ∃ k, NewtonLineSearchTerminatedAt ε g k ∧
    (∀ j : ℕ, j < k → ¬ NewtonLineSearchTerminatedAt ε g j) ∧
    ∀ t : ℕ, k ≤ t → x t = x k

/-- Unfolding `IsFiniteNewtonLineSearchSequence` gives the source finite-run semantics directly. -/
theorem isFiniteNewtonLineSearchSequence_iff
    (ε : ℝ) (x g : ℕ → Point) :
    IsFiniteNewtonLineSearchSequence ε x g ↔
      ∃ k, NewtonLineSearchTerminatedAt ε g k ∧
        (∀ j : ℕ, j < k → ¬ NewtonLineSearchTerminatedAt ε g j) ∧
        ∀ t : ℕ, k ≤ t → x t = x k :=
  Iff.rfl

/-- The source whole-sequence nontermination semantics: the stop test never succeeds. -/
def NewtonLineSearchDoesNotTerminate
    (ε : ℝ) (g : ℕ → Point) : Prop :=
  ∀ k, ¬ NewtonLineSearchTerminatedAt ε g k

/-- Unfolding `NewtonLineSearchDoesNotTerminate` says that every iterate fails the source stop
test. -/
theorem newtonLineSearchDoesNotTerminate_iff
    (ε : ℝ) (g : ℕ → Point) :
    NewtonLineSearchDoesNotTerminate ε g ↔
      ∀ k, ¬ NewtonLineSearchTerminatedAt ε g k :=
  Iff.rfl

/-- The source line-search requirement `(3.2.13)` for a Newton run: every active stage satisfies
the stated decrease inequality with one fixed positive constant `ηbar`. -/
def SatisfiesNewtonLineSearchDecrease
    (f : Point → ℝ) (ε : ℝ) (x g d : ℕ → Point) : Prop :=
  ∃ ηbar > 0, ∀ k : ℕ,
    ε < ‖g k‖ →
      ηbar * (((-(⟪d k, g k⟫)) / ‖d k‖) ^ (2 : ℕ)) ≤
        f (x k) - f (x (k + 1))

/-- Unfolding the source line-search requirement recovers exactly the inequality `(3.2.13)`. -/
theorem satisfiesNewtonLineSearchDecrease_iff
    (f : Point → ℝ) (ε : ℝ) (x g d : ℕ → Point) :
    SatisfiesNewtonLineSearchDecrease f ε x g d ↔
      ∃ ηbar > 0, ∀ k : ℕ,
        ε < ‖g k‖ →
          ηbar * (((-(⟪d k, g k⟫)) / ‖d k‖) ^ (2 : ℕ)) ≤
            f (x k) - f (x (k + 1)) :=
  Iff.rfl

variable {D : Set (EuclideanSpace ℝ (Fin n))}

/-- Helper for Chapter03 Theorem 3.2.5: the anchored lower level set contains its base point. -/
lemma self_mem_newtonLowerLevelSet (x0 : Point) :
    x0 ∈ lowerLevelSetOn Set.univ f x0 := by
  -- Unpack the lower-level-set definition at the base point.
  exact ⟨by simp, le_rfl⟩

/-- Helper for Chapter03 Theorem 3.2.5: convexity of the anchored lower level set keeps every
segment point inside that same level set. -/
lemma lineMap_mem_newtonLowerLevelSet
    {x0 x y : Point}
    (hLevelConvex : Convex ℝ (lowerLevelSetOn Set.univ f x0))
    (hx : x ∈ lowerLevelSetOn Set.univ f x0)
    (hy : y ∈ lowerLevelSetOn Set.univ f x0)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    AffineMap.lineMap x y t ∈ lowerLevelSetOn Set.univ f x0 := by
  -- Route correction: stay on the anchored lower level set directly instead of using the
  -- invalid Chapter 1 boundedness shortcut.
  simpa [AffineMap.lineMap_apply_module] using hLevelConvex.lineMap_mem hx hy (by simpa using ht)

/-- Helper for Chapter03 Theorem 3.2.5: the lower Hessian bound on the anchored lower level set
gives the tangent-plus-quadratic support inequality along that same set. -/
lemma strongSupportOnLowerLevelSet
    {x0 : Point} {m : ℝ}
    (hD_open : IsOpen D)
    (hD_convex : Convex ℝ D)
    (hC2 : ContDiffOn ℝ 2 f D)
    (hLevelSubset : lowerLevelSetOn Set.univ f x0 ⊆ D)
    (hLevelConvex : Convex ℝ (lowerLevelSetOn Set.univ f x0))
    (hLower : HasLowerLevelHessianLowerBound Set.univ f x0 m)
    {x y : Point}
    (hx : x ∈ lowerLevelSetOn Set.univ f x0)
    (hy : y ∈ lowerLevelSetOn Set.univ f x0) :
    f y ≥ f x + inner ℝ (∇ f x) (y - x) + (m / 2) * ‖y - x‖ ^ (2 : ℕ) := by
  let φ : ℝ → ℝ := fun t ↦ f (AffineMap.lineMap x y t)
  have hxD : x ∈ D := hLevelSubset hx
  have hyD : y ∈ D := hLevelSubset hy
  have hsegD :
      ∀ t ∈ Set.uIcc (0 : ℝ) 1, AffineMap.lineMap x y t ∈ D := by
    intro t ht
    exact hD_convex.lineMap_mem hxD hyD (by simpa [Set.uIcc_of_le zero_le_one] using ht)
  have hsegLevel :
      ∀ t ∈ Set.uIcc (0 : ℝ) 1, AffineMap.lineMap x y t ∈ lowerLevelSetOn Set.univ f x0 := by
    intro t ht
    exact lineMap_mem_newtonLowerLevelSet hLevelConvex hx hy (by simpa [Set.uIcc_of_le zero_le_one] using ht)
  have hTraceContDiff :
      ContDiffOn ℝ 2 φ (Set.uIcc (0 : ℝ) 1) := by
    -- The line trace stays inside `D`, so the `C²` hypothesis restricts to the unit interval.
    exact hC2.comp ((AffineMap.contDiff_lineMap x y).contDiffOn) (fun t ht => hsegD t ht)
  obtain ⟨ξ, hξ, hTaylor⟩ :=
    taylor_mean_remainder_lagrange_iteratedDeriv
      (f := φ) (x := 1) (x₀ := 0) (n := 1) zero_ne_one hTraceContDiff
  have hξu : ξ ∈ Set.uIcc (0 : ℝ) 1 := by
    exact ⟨le_of_lt hξ.1, le_of_lt hξ.2⟩
  have hφ0 : φ 0 = f x := by
    simp [φ]
  have hφ1 : φ 1 = f y := by
    simp [φ]
  have hφfirst :
      iteratedDerivWithin 1 φ (Set.uIcc (0 : ℝ) 1) 0 = inner ℝ (∇ f x) (y - x) := by
    have hφEq : φ = LineSearch.profile f x (y - x) := by
      funext t
      simp [φ, LineSearch.profile_apply, AffineMap.lineMap_apply_module', add_comm]
    have hs : UniqueDiffOn ℝ (Set.uIcc (0 : ℝ) 1) := by
      simpa [Set.uIcc_of_le zero_le_one] using uniqueDiffOn_Icc (show (0 : ℝ) < 1 by norm_num)
    have h0_mem : (0 : ℝ) ∈ Set.uIcc (0 : ℝ) 1 := by
      exact Set.mem_uIcc_of_le le_rfl zero_le_one
    have hTraceContDiffAt :
        ContDiffAt ℝ 2 (fun t : ℝ ↦ AffineMap.lineMap x y t) 0 := by
      simpa using (AffineMap.contDiff_lineMap x y : ContDiff ℝ 2 (AffineMap.lineMap x y : ℝ → Point)).contDiffAt
    have hφContDiffAt : ContDiffAt ℝ 2 φ 0 := by
      change ContDiffAt ℝ 2 (f ∘ AffineMap.lineMap x y) 0
      exact (hC2.contDiffAt (hD_open.mem_nhds (show AffineMap.lineMap x y (0 : ℝ) ∈ D by simpa using hxD))).comp 0 hTraceContDiffAt
    have hDiffx : DifferentiableAt ℝ f x :=
      (hC2.contDiffAt (hD_open.mem_nhds hxD)).differentiableAt (by norm_num)
    calc
      iteratedDerivWithin 1 φ (Set.uIcc (0 : ℝ) 1) 0 = iteratedDeriv 1 φ 0 := by
        exact iteratedDerivWithin_eq_iteratedDeriv hs (hφContDiffAt.of_le (by norm_num)) h0_mem
      _ = deriv φ 0 := by simp [iteratedDeriv_one]
      _ = inner ℝ (∇ f x) (y - x) := by
        -- Differentiate the line trace at the base point.
        rw [hφEq]
        simpa [real_inner_comm, zero_smul] using
          deriv_lineSearchObjective_apply f x (y - x) 0 (by simpa using hDiffx)
  have hφsecond :
      (m / 2) * ‖y - x‖ ^ (2 : ℕ) ≤ iteratedDeriv 2 φ ξ / 2 := by
    have hDiag :
        iteratedDeriv 2 φ ξ =
          (iteratedFDeriv ℝ 2 f (AffineMap.lineMap x y ξ)) ![y - x, y - x] := by
      rw [iteratedDeriv_eq_iterate]
      simpa [φ] using
        deriv2LineMap_eq_iteratedFDerivDiag
          (E := Point) (S := D) (f := f)
          hD_open hC2
          (I := Set.uIcc (0 : ℝ) 1)
          hsegD hξu
    have hBound :
        m * ‖y - x‖ ^ (2 : ℕ) ≤
          (iteratedFDeriv ℝ 2 f (AffineMap.lineMap x y ξ)) ![y - x, y - x] :=
      hLower _ (hsegLevel ξ hξu) (y - x)
    rw [hDiag]
    have htwo_nonneg : (0 : ℝ) ≤ 2 := by norm_num
    linarith
  have hTaylor' :
      φ 1 =
        φ 0 + iteratedDerivWithin 1 φ (Set.uIcc (0 : ℝ) 1) 0 + iteratedDeriv 2 φ ξ / 2 := by
    -- Expand the first-order Taylor remainder on the unit interval.
    have hbase :
        φ 1 - taylorWithinEval φ 1 (Set.uIcc (0 : ℝ) 1) 0 1 = iteratedDeriv 2 φ ξ / 2 := by
      simpa [pow_two] using hTaylor
    rw [taylorWithinEval_succ, taylor_within_zero_eval] at hbase
    calc
      φ 1 = (φ 1 - (φ 0 + iteratedDerivWithin 1 φ (Set.uIcc (0 : ℝ) 1) 0)) +
          (φ 0 + iteratedDerivWithin 1 φ (Set.uIcc (0 : ℝ) 1) 0) := by ring
      _ = iteratedDeriv 2 φ ξ / 2 + (φ 0 + iteratedDerivWithin 1 φ (Set.uIcc (0 : ℝ) 1) 0) := by
        simpa using congrArg (fun r ↦ r + (φ 0 + iteratedDerivWithin 1 φ (Set.uIcc (0 : ℝ) 1) 0))
          hbase
      _ = φ 0 + iteratedDerivWithin 1 φ (Set.uIcc (0 : ℝ) 1) 0 + iteratedDeriv 2 φ ξ / 2 := by
        ring
  calc
    f y = φ 1 := hφ1.symm
    _ = φ 0 + iteratedDerivWithin 1 φ (Set.uIcc (0 : ℝ) 1) 0 + iteratedDeriv 2 φ ξ / 2 := hTaylor'
    _ ≥ φ 0 + iteratedDerivWithin 1 φ (Set.uIcc (0 : ℝ) 1) 0 + (m / 2) * ‖y - x‖ ^ (2 : ℕ) := by
      gcongr
    _ = f x + inner ℝ (∇ f x) (y - x) + (m / 2) * ‖y - x‖ ^ (2 : ℕ) := by
      rw [hφ0, hφfirst]

/-- Helper for Chapter03 Theorem 3.2.5: the strong support inequality gives a uniform lower bound
for the objective on the anchored lower level set. -/
lemma objectiveLowerBoundOnLowerLevelSet
    {x0 : Point} {m : ℝ}
    (hm : 0 < m)
    (hD_open : IsOpen D)
    (hD_convex : Convex ℝ D)
    (hC2 : ContDiffOn ℝ 2 f D)
    (hLevelSubset : lowerLevelSetOn Set.univ f x0 ⊆ D)
    (hLevelConvex : Convex ℝ (lowerLevelSetOn Set.univ f x0))
    (hLower : HasLowerLevelHessianLowerBound Set.univ f x0 m) :
    ∃ c : ℝ, ∀ x ∈ lowerLevelSetOn Set.univ f x0, c ≤ f x := by
  let c : ℝ := f x0 - ‖∇ f x0‖ ^ (2 : ℕ) / (2 * m)
  refine ⟨c, ?_⟩
  intro x hx
  have hx0 : x0 ∈ lowerLevelSetOn Set.univ f x0 := by
    exact self_mem_lowerLevelSetOn Set.univ f (x0 := x0) (by simp)
  have hSupport :=
    strongSupportOnLowerLevelSet
      (f := f) (D := D) (x0 := x0) (m := m) (x := x0) (y := x)
      hD_open hD_convex hC2 hLevelSubset hLevelConvex hLower hx0 hx
  let dx : Point := x - x0
  have hInner :
      -(‖∇ f x0‖ * ‖dx‖) ≤ inner ℝ (∇ f x0) dx := by
    exact neg_le_of_abs_le (abs_real_inner_le_norm _ _)
  have hQuad :
      -(‖∇ f x0‖ ^ (2 : ℕ)) / (2 * m) ≤
        -(‖∇ f x0‖ * ‖dx‖) + (m / 2) * ‖dx‖ ^ (2 : ℕ) := by
    have hm_ne : m ≠ 0 := ne_of_gt hm
    have hScaled : 0 ≤ (m / 2) * (‖dx‖ - ‖∇ f x0‖ / m) ^ (2 : ℕ) := by
      positivity
    have hExpand :
        -(‖∇ f x0‖ ^ (2 : ℕ)) / (2 * m) =
          -(‖∇ f x0‖ * ‖dx‖) + (m / 2) * ‖dx‖ ^ (2 : ℕ) -
            (m / 2) * (‖dx‖ - ‖∇ f x0‖ / m) ^ (2 : ℕ) := by
      field_simp [pow_two, hm_ne]
      ring
    linarith
  have hLinear :
      c ≤ f x0 + inner ℝ (∇ f x0) dx + (m / 2) * ‖dx‖ ^ (2 : ℕ) := by
    dsimp [c]
    have hInnerQuad :
        -(‖∇ f x0‖ * ‖dx‖) + (m / 2) * ‖dx‖ ^ (2 : ℕ) ≤
          inner ℝ (∇ f x0) dx + (m / 2) * ‖dx‖ ^ (2 : ℕ) := by
      linarith
    have hCore :
        -(‖∇ f x0‖ ^ (2 : ℕ)) / (2 * m) ≤
          inner ℝ (∇ f x0) dx + (m / 2) * ‖dx‖ ^ (2 : ℕ) :=
      le_trans hQuad hInnerQuad
    have hAdd :
        f x0 + -(‖∇ f x0‖ ^ (2 : ℕ)) / (2 * m) ≤
          f x0 + (inner ℝ (∇ f x0) dx + (m / 2) * ‖dx‖ ^ (2 : ℕ)) := by
      exact add_le_add_right hCore (f x0)
    simpa [← neg_div, sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using! hAdd
  simpa [dx] using le_trans hLinear hSupport

/-- Helper for Chapter03 Theorem 3.2.5: the terminal iterate of a finite Newton run still belongs
to the anchored lower level set because every earlier active step decreases the objective. -/
lemma terminalIterate_mem_lowerLevelSet_of_finiteRun
    {ε : ℝ} {x0 : Point} {x g d : ℕ → Point} {α : ℕ → ℝ}
    {G : ℕ → Point →L[ℝ] Point}
    (hSeq : IsNewtonLineSearchSequence f ε x0 x g d α G)
    (hε0 : ε = 0)
    (hFinite : IsFiniteNewtonLineSearchSequence ε x g)
    (hDecrease : SatisfiesNewtonLineSearchDecrease f ε x g d) :
    ∃ kStop, NewtonLineSearchTerminatedAt ε g kStop ∧
      x kStop ∈ lowerLevelSetOn Set.univ f x0 ∧
      (∀ t : ℕ, kStop ≤ t → x t = x kStop) := by
  rcases hSeq with ⟨hε, hx0, hGrad, hFDeriv, hNewton, hNext⟩
  rcases hFinite with ⟨kStop, hkStop, hkFirst, hkTail⟩
  rcases hDecrease with ⟨ηbar, hηbar, hDrop⟩
  have hprefix :
      ∀ j : ℕ, j ≤ kStop → x j ∈ lowerLevelSetOn Set.univ f x0 := by
    intro j hj
    induction j with
    | zero =>
        simpa [hx0] using self_mem_lowerLevelSetOn Set.univ f (x0 := x0) (by simp)
    | succ j ih =>
        have hjlt : j < kStop := Nat.lt_of_succ_le hj
        have hjActive : ε < ‖g j‖ := by
          have hNotLe : ¬ ‖g j‖ ≤ 0 := by
            simpa [newtonLineSearchTerminatedAt_iff, hε0] using hkFirst j hjlt
          have hPos : 0 < ‖g j‖ := by
            have hNonneg : 0 ≤ ‖g j‖ := norm_nonneg _
            linarith
          simpa [hε0] using hPos
        have hjMem : x j ∈ lowerLevelSetOn Set.univ f x0 := ih (Nat.le_of_succ_le hj)
        have hDropLe : f (x (j + 1)) ≤ f (x j) := by
          have hDropNonneg := hDrop j hjActive
          have hLeftNonneg :
              0 ≤ ηbar * (((-(⟪d j, g j⟫)) / ‖d j‖) ^ (2 : ℕ)) := by
            positivity
          linarith
        exact ⟨by simp, le_trans hDropLe hjMem.2⟩
  exact ⟨kStop, hkStop, hprefix kStop le_rfl, hkTail⟩

/-- Helper for Chapter03 Theorem 3.2.5: in the finite-run branch, the gradient norm tail is
identically zero because the sequence becomes constant at the first terminal iterate. -/
lemma newtonGradientTendstoZero_ofFiniteRun
    {ε : ℝ} {x0 : Point} {x g d : ℕ → Point} {α : ℕ → ℝ}
    {G : ℕ → Point →L[ℝ] Point}
    (hSeq : IsNewtonLineSearchSequence f ε x0 x g d α G)
    (hε0 : ε = 0)
    (hFinite : IsFiniteNewtonLineSearchSequence ε x g)
    (hDecrease : SatisfiesNewtonLineSearchDecrease f ε x g d) :
    Tendsto (fun k : ℕ ↦ ‖∇ f (x k)‖) atTop (nhds (0 : ℝ)) := by
  rcases terminalIterate_mem_lowerLevelSet_of_finiteRun
      (f := f) (ε := ε) (x0 := x0) (x := x) (g := g) (d := d) (α := α) (G := G)
      hSeq hε0 hFinite hDecrease with
    ⟨kStop, hkStop, _, hkTail⟩
  have hkNorm : ‖g kStop‖ = 0 := by
    have hkLe : ‖g kStop‖ ≤ 0 := by
      simpa [hε0] using (newtonLineSearchTerminatedAt_iff ε g kStop).1 hkStop
    have hkNonneg : 0 ≤ ‖g kStop‖ := norm_nonneg _
    linarith
  have hkGrad : ∇ f (x kStop) = 0 := by
    rw [hSeq.gradient_eq kStop]
    exact norm_eq_zero.mp hkNorm
  have hEventually :
      (fun k : ℕ ↦ ‖∇ f (x k)‖) =ᶠ[atTop] fun _ : ℕ ↦ (0 : ℝ) := by
    refine Filter.eventually_atTop.2 ?_
    refine ⟨kStop, ?_⟩
    intro t ht
    change ‖∇ f (x t)‖ = 0
    rw [hkTail t ht, hkGrad]
    simp
  exact (tendsto_congr' hEventually).2 tendsto_const_nhds

/-- Helper for Chapter03 Theorem 3.2.5: on a genuinely nonterminating run with zero tolerance,
every iterate remains on the anchored lower level set because every step is active and decreases
the objective. -/
lemma iterate_mem_lowerLevelSet_of_doesNotTerminate
    {ε : ℝ} {x0 : Point} {x g d : ℕ → Point} {α : ℕ → ℝ}
    {G : ℕ → Point →L[ℝ] Point}
    (hSeq : IsNewtonLineSearchSequence f ε x0 x g d α G)
    (hε0 : ε = 0)
    (hNoTerminate : NewtonLineSearchDoesNotTerminate ε g)
    (hDecrease : SatisfiesNewtonLineSearchDecrease f ε x g d) :
    ∀ k : ℕ, x k ∈ lowerLevelSetOn Set.univ f x0 := by
  rcases hSeq with ⟨hε, hx0, hGrad, hFDeriv, hNewton, hNext⟩
  rcases hDecrease with ⟨ηbar, hηbar, hDrop⟩
  intro k
  induction k with
  | zero =>
      simpa [hx0] using self_mem_lowerLevelSetOn Set.univ f (x0 := x0) (by simp)
  | succ k ih =>
      have hkActive : ε < ‖g k‖ := by
        have hNotLe : ¬ ‖g k‖ ≤ 0 := by
          simpa [newtonLineSearchTerminatedAt_iff, hε0] using hNoTerminate k
        have hPos : 0 < ‖g k‖ := by
          have hNonneg : 0 ≤ ‖g k‖ := norm_nonneg _
          linarith
        simpa [hε0] using hPos
      have hDropLe : f (x (k + 1)) ≤ f (x k) := by
        have hDropNonneg := hDrop k hkActive
        have hLeftNonneg :
            0 ≤ ηbar * (((-(⟪d k, g k⟫)) / ‖d k‖) ^ (2 : ℕ)) := by
          positivity
        linarith
      exact ⟨by simp, le_trans hDropLe ih.2⟩

/-- Helper for Chapter03 Theorem 3.2.5: at a `C²` point, the Hessian pairing agrees with the
second iterated Fréchet derivative. -/
private lemma inner_hessianAt_apply_eq_iteratedFDeriv_of_contDiffAt_local
    {x y z : Point}
    (hC2 : ContDiffAt ℝ 2 f x) :
    inner ℝ z (hessianAt f x y) = (iteratedFDeriv ℝ 2 f x) ![y, z] := by
  exact TaylorExpansion.inner_hessianAt_apply_eq_iteratedFDeriv_of_contDiffAt (f := f) (x := x) (y := y) (z := z) hC2

/-- Helper for Chapter03 Theorem 3.2.5: on the diagonal, the Hessian quadratic form is exactly
the second iterated Fréchet derivative. -/
lemma hessianQuadraticAt_eq_iteratedFDeriv_diag_of_contDiffAt_local
    {x y : Point}
    (hC2 : ContDiffAt ℝ 2 f x) :
    hessianQuadraticAt f x y = (iteratedFDeriv ℝ 2 f x) ![y, y] := by
  -- Specialize the bilinear Hessian bridge to the same direction twice.
  exact hessianQuadraticAt_eq_iteratedFDeriv_diag_of_contDiffAt (f := f) (x := x) (y := y) hC2

/-- Helper for Chapter03 Theorem 3.2.5: the Hessian operator is symmetric at every `C²` point. -/
lemma hessianAt_toLinearMap_isSymmetric_of_contDiffAt_local
    {x : Point}
    (hC2 : ContDiffAt ℝ 2 f x) :
    ((hessianAt f x).toLinearMap).IsSymmetric := by
  exact hessianAt_toLinearMap_isSymmetric_of_contDiffAt (f := f) (x := x) hC2

/-- Helper for Chapter03 Theorem 3.2.5: on the anchored lower level set, the derivative of the
gradient has operator norm bounded by the upper Hessian constant. -/
private lemma fderivGradient_norm_le_of_levelHessianBounds
    {x0 z : Point} {m M : ℝ}
    (hm : 0 < m)
    (hM_nonneg : 0 ≤ M)
    (hDOpen : IsOpen D)
    (hC2 : ContDiffOn ℝ 2 f D)
    (hLevelSubset : lowerLevelSetOn Set.univ f x0 ⊆ D)
    (hLower : HasLowerLevelHessianLowerBound Set.univ f x0 m)
    (hUpper : HasLowerLevelHessianUpperBound Set.univ f x0 M)
    (hz : z ∈ lowerLevelSetOn Set.univ f x0) :
    ‖fderiv ℝ (∇ f) z‖ ≤ M := by
  let A : Point →L[ℝ] Point := fderiv ℝ (∇ f) z
  have hzD : z ∈ D := hLevelSubset hz
  have hC2z : ContDiffAt ℝ 2 f z := hC2.contDiffAt (hDOpen.mem_nhds hzD)
  have hsymm : A.IsSymmetric := by
    -- Keep the operator estimates in the Hessian spelling where symmetry is already packaged.
    change ((hessianAt f z).toLinearMap).IsSymmetric
    exact hessianAt_toLinearMap_isSymmetric_of_contDiffAt_local (f := f) (x := z) hC2z
  rw [A.norm_eq_iSup_rayleighQuotient hsymm]
  refine ciSup_le ?_
  intro u
  by_cases hu : u = 0
  · simp [A, ContinuousLinearMap.rayleighQuotient, hu, hM_nonneg]
  have hlower :
      0 ≤ inner ℝ u (A u) := by
    have hbound : m * ‖u‖ ^ (2 : ℕ) ≤ (iteratedFDeriv ℝ 2 f z) ![u, u] :=
      hLower z hz u
    rw [← hessianQuadraticAt_eq_iteratedFDeriv_diag_of_contDiffAt_local
      (f := f) (x := z) (y := u) hC2z] at hbound
    have hmul_nonneg : 0 ≤ m * ‖u‖ ^ (2 : ℕ) := by
      positivity
    exact le_trans hmul_nonneg hbound
  have hupper :
      inner ℝ u (A u) ≤ M * ‖u‖ ^ (2 : ℕ) := by
    have hbound : (iteratedFDeriv ℝ 2 f z) ![u, u] ≤ M * ‖u‖ ^ (2 : ℕ) :=
      hUpper z hz u
    rw [← hessianQuadraticAt_eq_iteratedFDeriv_diag_of_contDiffAt_local
      (f := f) (x := z) (y := u) hC2z] at hbound
    exact hbound
  have hu_norm_sq_pos : 0 < ‖u‖ ^ (2 : ℕ) := by
    have hu_norm_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
    positivity
  have hrq_nonneg : 0 ≤ A.rayleighQuotient u := by
    rw [ContinuousLinearMap.rayleighQuotient, ContinuousLinearMap.reApplyInnerSelf_apply]
    simpa [real_inner_comm] using div_nonneg hlower (pow_two_nonneg ‖u‖)
  have hrq_le : A.rayleighQuotient u ≤ M := by
    rw [ContinuousLinearMap.rayleighQuotient, ContinuousLinearMap.reApplyInnerSelf_apply]
    exact (div_le_iff₀ hu_norm_sq_pos).2 (by simpa [real_inner_comm] using hupper)
  simpa [abs_of_nonneg hrq_nonneg] using hrq_le

/-- Helper for Chapter03 Theorem 3.2.5: on a nonterminating zero-tolerance Newton run, every
active step contributes a fixed multiple of `‖∇ f (x k)‖²` to the objective decrease. -/
lemma activeNewtonDrop_ge_gradientNormSq
    {ε : ℝ} {x0 : Point} {x g d : ℕ → Point} {α : ℕ → ℝ}
    {G : ℕ → Point →L[ℝ] Point} {m M : ℝ}
    (hSeq : IsNewtonLineSearchSequence f ε x0 x g d α G)
    (hDOpen : IsOpen D)
    (hC2 : ContDiffOn ℝ 2 f D)
    (hm : 0 < m)
    (hM : 0 < M)
    (hLower : HasLowerLevelHessianLowerBound Set.univ f x0 m)
    (hUpper : HasLowerLevelHessianUpperBound Set.univ f x0 M)
    (hLevelSubset : lowerLevelSetOn Set.univ f x0 ⊆ D)
    (hε0 : ε = 0)
    (hNoTerminate : NewtonLineSearchDoesNotTerminate ε g)
    (hDecrease : SatisfiesNewtonLineSearchDecrease f ε x g d) :
    ∃ ηbar > 0, ∀ k : ℕ,
      ηbar * ((m / M) ^ (2 : ℕ)) * ‖∇ f (x k)‖ ^ (2 : ℕ) ≤
        f (x k) - f (x (k + 1)) := by
  rcases hSeq with ⟨hε, hx0, hGrad, hFDeriv, hNewton, hNext⟩
  rcases hDecrease with ⟨ηbar, hηbar, hDrop⟩
  have hDecrease' : SatisfiesNewtonLineSearchDecrease f ε x g d := ⟨ηbar, hηbar, hDrop⟩
  refine ⟨ηbar, hηbar, ?_⟩
  intro k
  have hkActive : ε < ‖g k‖ := by
    have hNotLe : ¬ ‖g k‖ ≤ 0 := by
      simpa [newtonLineSearchTerminatedAt_iff, hε0] using hNoTerminate k
    have hPos : 0 < ‖g k‖ := by
      have hNonneg : 0 ≤ ‖g k‖ := norm_nonneg _
      linarith
    simpa [hε0] using hPos
  have hkLevel :
      x k ∈ lowerLevelSetOn Set.univ f x0 :=
    iterate_mem_lowerLevelSet_of_doesNotTerminate
      (f := f) (ε := ε) (x0 := x0) (x := x) (g := g) (d := d) (α := α) (G := G)
      (by exact ⟨hε, hx0, hGrad, hFDeriv, hNewton, hNext⟩) hε0 hNoTerminate hDecrease' k
  have hkD : x k ∈ D := hLevelSubset hkLevel
  have hC2k : ContDiffAt ℝ 2 f (x k) := hC2.contDiffAt (hDOpen.mem_nhds hkD)
  have hG : fderiv ℝ (∇ f) (x k) = G k := (hFDeriv k hkActive).fderiv
  have hgNormPos : 0 < ‖g k‖ := by
    simpa [hε0] using hkActive
  have hgNe : g k ≠ 0 := norm_ne_zero_iff.mp hgNormPos.ne'
  have hdNe : d k ≠ 0 := by
    intro hdZero
    have hZero : g k = 0 := by
      have hNewtonEq := hNewton k hkActive
      simpa [hdZero] using hNewtonEq
    exact hgNe hZero
  have hCurvature :
      m * ‖d k‖ ^ (2 : ℕ) ≤ -⟪d k, g k⟫ := by
    have hbound : m * ‖d k‖ ^ (2 : ℕ) ≤ inner ℝ (d k) ((fderiv ℝ (∇ f) (x k)) (d k)) := by
      have hLowerAt : m * ‖d k‖ ^ (2 : ℕ) ≤ (iteratedFDeriv ℝ 2 f (x k)) ![d k, d k] :=
        hLower (x k) hkLevel (d k)
      rw [← hessianQuadraticAt_eq_iteratedFDeriv_diag_of_contDiffAt_local
        (f := f) (x := x k) (y := d k) hC2k] at hLowerAt
      simpa [hessianQuadraticAt, hessianAt] using hLowerAt
    rw [hG, hNewton k hkActive] at hbound
    simpa using hbound
  have hOperatorNorm :
      ‖G k‖ ≤ M := by
    have hNormBound :=
      fderivGradient_norm_le_of_levelHessianBounds
        (f := f) (D := D) (x0 := x0) (z := x k) (m := m) (M := M)
        hm hM.le hDOpen hC2 hLevelSubset hLower hUpper hkLevel
    simpa [hG] using hNormBound
  have hGradientNorm :
      ‖g k‖ ≤ M * ‖d k‖ := by
    calc
      ‖g k‖ = ‖G k (d k)‖ := by
        rw [hNewton k hkActive]
        simp
      _ ≤ ‖G k‖ * ‖d k‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ M * ‖d k‖ := mul_le_mul_of_nonneg_right hOperatorNorm (norm_nonneg _)
  have hRatioLower :
      (m / M) * ‖g k‖ ≤ (-(⟪d k, g k⟫)) / ‖d k‖ := by
    have hdNormPos : 0 < ‖d k‖ := norm_pos_iff.mpr hdNe
    have hDivNorm : ‖g k‖ / M ≤ ‖d k‖ := by
      exact (div_le_iff₀ hM).2 (by simpa [mul_comm] using hGradientNorm)
    have hMulDivNorm : (m / M) * ‖g k‖ ≤ m * ‖d k‖ := by
      simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using
        mul_le_mul_of_nonneg_left hDivNorm hm.le
    have hCurvatureDiv : m * ‖d k‖ ≤ (-(⟪d k, g k⟫)) / ‖d k‖ := by
      exact (le_div_iff₀ hdNormPos).2 (by simpa [pow_two, mul_assoc] using hCurvature)
    exact le_trans hMulDivNorm hCurvatureDiv
  have hRatioNonneg : 0 ≤ (-(⟪d k, g k⟫)) / ‖d k‖ := by
    have hLeftNonneg : 0 ≤ (m / M) * ‖g k‖ := by positivity
    exact le_trans hLeftNonneg hRatioLower
  have hRatioSq :
      (((m / M) * ‖g k‖) ^ (2 : ℕ)) ≤ (((-(⟪d k, g k⟫)) / ‖d k‖) ^ (2 : ℕ)) := by
    exact pow_le_pow_left₀ (by positivity) hRatioLower 2
  have hStepDrop := hDrop k hkActive
  have hStrengthened :
      ηbar * (((m / M) * ‖g k‖) ^ (2 : ℕ)) ≤ f (x k) - f (x (k + 1)) := by
    have hScaled :
        ηbar * (((m / M) * ‖g k‖) ^ (2 : ℕ)) ≤
          ηbar * (((-(⟪d k, g k⟫)) / ‖d k‖) ^ (2 : ℕ)) := by
      exact mul_le_mul_of_nonneg_left hRatioSq hηbar.le
    exact le_trans hScaled hStepDrop
  -- Rewrite the fixed decrease estimate in the textbook `‖∇ f (x k)‖²` spelling.
  rw [(hGrad k).gradient]
  simpa [pow_two, mul_assoc, mul_left_comm, mul_comm] using hStrengthened

/-- Helper for Chapter03 Theorem 3.2.5: the no-stop branch follows from a fixed objective-drop
estimate and the lower bound on the anchored lower level set. -/
lemma newtonGradientTendstoZero_ofDoesNotTerminate
    {ε : ℝ} {x0 : Point} {x g d : ℕ → Point} {α : ℕ → ℝ}
    {G : ℕ → Point →L[ℝ] Point} {m M : ℝ}
    (hSeq : IsNewtonLineSearchSequence f ε x0 x g d α G)
    (hDOpen : IsOpen D)
    (hDConvex : Convex ℝ D)
    (hC2 : ContDiffOn ℝ 2 f D)
    (hm : 0 < m)
    (hM : 0 < M)
    (hLower : HasLowerLevelHessianLowerBound Set.univ f x0 m)
    (hUpper : HasLowerLevelHessianUpperBound Set.univ f x0 M)
    (hLevelSubset : lowerLevelSetOn Set.univ f x0 ⊆ D)
    (hLevelConvex : Convex ℝ (lowerLevelSetOn Set.univ f x0))
    (hε0 : ε = 0)
    (hNoTerminate : NewtonLineSearchDoesNotTerminate ε g)
    (hDecrease : SatisfiesNewtonLineSearchDecrease f ε x g d) :
    Tendsto (fun k : ℕ ↦ ‖∇ f (x k)‖) atTop (nhds (0 : ℝ)) := by
  obtain ⟨c, hc⟩ :=
    objectiveLowerBoundOnLowerLevelSet
      (f := f) (D := D) (x0 := x0) (m := m)
      hm hDOpen hDConvex hC2 hLevelSubset hLevelConvex hLower
  obtain ⟨ηbar, hηbar, hStepDrop⟩ :=
    activeNewtonDrop_ge_gradientNormSq
      (f := f) (D := D) (ε := ε) (x0 := x0) (x := x) (g := g) (d := d) (α := α) (G := G)
      (m := m) (M := M)
      hSeq hDOpen hC2 hm hM hLower hUpper hLevelSubset hε0 hNoTerminate hDecrease
  have hObjectiveAntitone : Antitone (fun k : ℕ ↦ f (x k)) := by
    refine antitone_nat_of_succ_le fun k ↦ ?_
    have hNonneg :
        0 ≤ ηbar * ((m / M) ^ (2 : ℕ)) * ‖∇ f (x k)‖ ^ (2 : ℕ) := by
      positivity
    have hStep := hStepDrop k
    linarith
  by_cases hGradTendsto : Tendsto ((∇ f) ∘ x) atTop (nhds 0)
  · exact tendsto_zero_iff_norm_tendsto_zero.mp hGradTendsto
  · obtain ⟨δ, hδ, hFreq⟩ :=
      frequently_gradientNorm_ge_of_not_tendsto_zero (f := f) (x := x) hGradTendsto
    let drop : ℝ := ηbar * ((m / M) ^ (2 : ℕ)) * δ ^ (2 : ℕ)
    have hDropPos : 0 < drop := by
      positivity
    obtain ⟨φ, hφmono, hφfreq⟩ := extraction_of_frequently_atTop hFreq
    have hDropAtLargeGradient :
        ∀ n : ℕ, f (x (φ n)) - f (x (φ n + 1)) ≥ drop := by
      intro n
      have hStep := hStepDrop (φ n)
      have hSq : δ ^ (2 : ℕ) ≤ ‖∇ f (x (φ n))‖ ^ (2 : ℕ) := by
        nlinarith [hδ, hφfreq n, norm_nonneg (∇ f (x (φ n)))]
      have hCoefNonneg : 0 ≤ ηbar * ((m / M) ^ (2 : ℕ)) := by
        positivity
      dsimp [drop]
      nlinarith
    have hSubsequenceDrop :
        ∀ n : ℕ, f (x (φ n + 1)) ≤ f (x 0) - (((n + 1 : ℕ) : ℝ) * drop) := by
      intro n
      induction n with
      | zero =>
          have hMono0 : f (x (φ 0)) ≤ f (x 0) := hObjectiveAntitone (Nat.zero_le _)
          have hStep0 := hDropAtLargeGradient 0
          have hStep0' : f (x (φ 0 + 1)) ≤ f (x (φ 0)) - drop := by
            linarith
          have hGoal :
              f (x (φ 0)) - drop ≤ f (x 0) - (((0 + 1 : ℕ) : ℝ) * drop) := by
            norm_num
            linarith
          exact le_trans hStep0' hGoal
      | succ n ih =>
          have hMono :
              f (x (φ (n + 1))) ≤ f (x (φ n + 1)) := by
            exact hObjectiveAntitone (Nat.succ_le_of_lt (hφmono (Nat.lt_succ_self n)))
          have hStep := hDropAtLargeGradient (n + 1)
          have hStep' : f (x (φ (n + 1) + 1)) ≤ f (x (φ (n + 1))) - drop := by
            linarith
          have hMono' : f (x (φ (n + 1))) - drop ≤ f (x (φ n + 1)) - drop := by
            linarith
          have hGoal :
              f (x (φ n + 1)) - drop ≤
                f (x 0) - (((n + 1 + 1 : ℕ) : ℝ) * drop) := by
            have hGoal' := sub_le_sub_right ih drop
            have hCast :
                (((n + 1 + 1 : ℕ) : ℝ) * drop) =
                  (((n + 1 : ℕ) : ℝ) * drop) + drop := by
              norm_num [Nat.cast_add, add_mul, mul_add]
            rw [hCast]
            simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using hGoal'
          exact le_trans hStep' (le_trans hMono' hGoal)
    have hAtBot' : Tendsto (fun k : ℕ ↦ f (x k)) atTop atBot := by
      rw [tendsto_atTop_atBot_iff_of_antitone hObjectiveAntitone]
      intro b
      obtain ⟨N, hN⟩ := exists_nat_gt ((f (x 0) - b) / drop)
      refine ⟨φ N + 1, ?_⟩
      have hNReal : ((f (x 0) - b) / drop) < (N : ℝ) := by
        exact_mod_cast hN
      have hBoundN : f (x 0) - b < (N : ℝ) * drop := by
        exact (div_lt_iff₀ hDropPos).mp hNReal
      have hBound : f (x 0) - (((N + 1 : ℕ) : ℝ) * drop) ≤ b := by
        have hTail :
            f (x 0) - (((N + 1 : ℕ) : ℝ) * drop) ≤ f (x 0) - (N : ℝ) * drop := by
          have hDropNonneg : 0 ≤ drop := hDropPos.le
          push_cast
          nlinarith
        linarith
      exact le_trans (hSubsequenceDrop N) hBound
    have hEventually : ∀ᶠ k : ℕ in atTop, f (x k) < c := by
      exact hAtBot'.eventually (eventually_lt_atBot c)
    have hImpossible : ∀ᶠ k : ℕ in atTop, ¬ f (x k) < c := by
      refine Filter.Eventually.of_forall ?_
      intro k hklt
      have hkLevel :
          x k ∈ lowerLevelSetOn Set.univ f x0 :=
        iterate_mem_lowerLevelSet_of_doesNotTerminate
          (f := f) (ε := ε) (x0 := x0) (x := x) (g := g) (d := d) (α := α) (G := G)
          hSeq hε0 hNoTerminate hDecrease k
      exact not_lt_of_ge (hc (x k) hkLevel) hklt
    obtain ⟨i, hi, hi'⟩ := (hImpossible.and hEventually).exists
    exact (hi hi').elim

/-- Helper for Chapter03 Theorem 3.2.5: a minimizer on the anchored lower level set is at
distance at most `(2 / m) * ‖∇ f x‖` from every point of that level set. -/
lemma distToLowerLevelMinimizer_le_two_div_mul_gradientNorm
    {x0 x xStar : Point} {m : ℝ}
    (hm : 0 < m)
    (hDOpen : IsOpen D)
    (hDConvex : Convex ℝ D)
    (hC2 : ContDiffOn ℝ 2 f D)
    (hLevelSubset : lowerLevelSetOn Set.univ f x0 ⊆ D)
    (hLevelConvex : Convex ℝ (lowerLevelSetOn Set.univ f x0))
    (hLower : HasLowerLevelHessianLowerBound Set.univ f x0 m)
    (hxStar : xStar ∈ lowerLevelSetOn Set.univ f x0)
    (hxStarMin : ∀ ⦃y : Point⦄, y ∈ lowerLevelSetOn Set.univ f x0 → f xStar ≤ f y)
    (hx : x ∈ lowerLevelSetOn Set.univ f x0) :
    ‖x - xStar‖ ≤ (2 / m) * ‖∇ f x‖ := by
  have hSupport :=
    strongSupportOnLowerLevelSet
      (f := f) (D := D) (x0 := x0) (m := m) (x := x) (y := xStar)
      hDOpen hDConvex hC2 hLevelSubset hLevelConvex hLower hx hxStar
  have hMin : f xStar ≤ f x := @hxStarMin x hx
  have hQuad :
      (m / 2) * ‖xStar - x‖ ^ (2 : ℕ) ≤ -inner ℝ (∇ f x) (xStar - x) := by
    linarith
  have hInner :
      -inner ℝ (∇ f x) (xStar - x) ≤ ‖∇ f x‖ * ‖xStar - x‖ := by
    have habs :
        |inner ℝ (∇ f x) (xStar - x)| ≤ ‖∇ f x‖ * ‖xStar - x‖ :=
      abs_real_inner_le_norm _ _
    exact le_trans (neg_le_abs _) habs
  have hdist_eq : ‖xStar - x‖ = ‖x - xStar‖ := by
    simpa [sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using norm_neg (x - xStar)
  by_cases hdist_zero : ‖xStar - x‖ = 0
  · rw [← hdist_eq, hdist_zero]
    positivity
  · have hdist_pos : 0 < ‖xStar - x‖ :=
      lt_of_le_of_ne (norm_nonneg _) (by simpa [eq_comm] using hdist_zero)
    have hLinear : (m / 2) * ‖xStar - x‖ ≤ ‖∇ f x‖ := by
      nlinarith [hQuad, hInner, hm, norm_nonneg (∇ f x), norm_nonneg (xStar - x)]
    have hDiv : ‖xStar - x‖ ≤ ‖∇ f x‖ / (m / 2) := by
      exact (le_div_iff₀ (by positivity : 0 < m / 2)).2 (by simpa [mul_comm] using hLinear)
    simpa [hdist_eq, div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using hDiv

/-- Chapter03 Theorem 3.2.5 (1): for Newton data `ε, x0, x, g, d, α, G` generated by the Newton
equation and update rules, if the source Hessian bound package `(3.2.12)` holds on the full level
set `L(x0)` determined by the actual initial point `x0`, namely a positive lower bound together
with a finite upper bound for the Hessian there, the anchored lower level set itself is convex,
that level set stays inside the `C²` domain `D`, and the source line-search decrease inequality
`(3.2.13)` holds at each active Newton stage `ε < ‖g k‖`, then the gradient norms along the
Newton iterates tend to `0`. The textbook whole-sequence reading is restored here by the exact
stopping rule `ε = 0` together with the source-facing run semantics that the sequence is either
finite with a first terminal iterate and constant tail from that iterate onward or genuinely
nonterminating. -/
theorem newtonSequence_gradient_tendsto_zero
    :
    ∀ {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
      {D : Set (EuclideanSpace ℝ (Fin n))}
      {ε : ℝ} {x0 : EuclideanSpace ℝ (Fin n)}
      {x g d : ℕ → EuclideanSpace ℝ (Fin n)} {α : ℕ → ℝ}
      {G : ℕ → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)},
      IsNewtonLineSearchSequence f ε x0 x g d α G →
      IsOpen D →
      Convex ℝ D →
      ContDiffOn ℝ 2 f D →
      (∃ m > 0, HasLowerLevelHessianLowerBound Set.univ f x0 m) →
      (∃ M > 0, HasLowerLevelHessianUpperBound Set.univ f x0 M) →
      lowerLevelSetOn Set.univ f x0 ⊆ D →
      Convex ℝ (lowerLevelSetOn Set.univ f x0) →
      ε = 0 →
      (IsFiniteNewtonLineSearchSequence ε x g ∨ NewtonLineSearchDoesNotTerminate ε g) →
      SatisfiesNewtonLineSearchDecrease f ε x g d →
      Tendsto (fun k : ℕ ↦ ‖∇ f (x k)‖) atTop (nhds (0 : ℝ)) := by
  intro n f D ε x0 x g d α G hSeq hDOpen hDConvex hC2 hLower hUpper hLevelSubset
    hLevelConvex hε0 hRun hDecrease
  rcases hLower with ⟨m, hm, hLower⟩
  rcases hUpper with ⟨M, hM, hUpper⟩
  rcases hRun with hFinite | hNoTerminate
  · -- The finite branch is already solved by the constant-tail semantics.
    exact newtonGradientTendstoZero_ofFiniteRun
      (f := f) (ε := ε) (x0 := x0) (x := x) (g := g) (d := d) (α := α) (G := G)
      hSeq hε0 hFinite hDecrease
  · -- The nonterminating branch uses the fixed Newton decrease estimate on every active step.
    exact
      newtonGradientTendstoZero_ofDoesNotTerminate
        (f := f) (D := D) (ε := ε) (x0 := x0) (x := x) (g := g) (d := d) (α := α) (G := G)
        (m := m) (M := M)
        hSeq hDOpen hDConvex hC2 hm hM hLower hUpper hLevelSubset hLevelConvex hε0
        hNoTerminate hDecrease

/-- Chapter03 Theorem 3.2.5 (2): under the part `(1)` hypothesis package together with the explicit
convexity side condition on the anchored lower level set `L(x0) = lowerLevelSetOn Set.univ f x0`
needed to justify the source proof's step from `(3.2.12)` to uniform convexity on `L(x0)`, plus
the minimal compactness side condition ensuring that cluster points of the Newton iterates stay in
that anchored level set and that `f` attains a minimizer there, the Newton iterates converge to
the unique minimizer of `f` itself. As in part `(1)`, the source decrease inequality is imposed
only on active stages `ε < ‖g k‖`, and the exact stopping rule together with the source-facing
finite-or-nonterminating run semantics make the `ℕ`-indexed Lean sequence match the textbook
sequence generated by Newton's algorithm: a finite run now records a first stop-test index with a
constant tail from that generated iterate onward. The canonical global minimizer surface is
recorded as an `iff` over `IsMinOn f Set.univ` so the source wording “the unique minimizer of
`f`” is preserved without localizing the conclusion to minimizers on `D`; the Hessian hypothesis
remains the source full-level-set condition `(3.2.12)` on `L(x0)`, including both the positive
lower bound and the finite upper bound used in the source proof's curvature-ratio estimate `m /
M`, and the theorem records the source-faithful domain side condition `lowerLevelSetOn Set.univ f
x0 ⊆ D` instead of external iterate-membership bookkeeping. -/
theorem newtonSequence_tendsto_minimizer
    :
    ∀ {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
      {D : Set (EuclideanSpace ℝ (Fin n))}
      {ε : ℝ} {x0 : EuclideanSpace ℝ (Fin n)}
      {x g d : ℕ → EuclideanSpace ℝ (Fin n)} {α : ℕ → ℝ}
      {G : ℕ → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)},
      IsNewtonLineSearchSequence f ε x0 x g d α G →
      IsOpen D →
      Convex ℝ D →
      ContDiffOn ℝ 2 f D →
      (∃ m > 0, HasLowerLevelHessianLowerBound Set.univ f x0 m) →
      (∃ M > 0, HasLowerLevelHessianUpperBound Set.univ f x0 M) →
      lowerLevelSetOn Set.univ f x0 ⊆ D →
      Convex ℝ (lowerLevelSetOn Set.univ f x0) →
      IsCompact (lowerLevelSetOn Set.univ f x0) →
      ε = 0 →
      (IsFiniteNewtonLineSearchSequence ε x g ∨ NewtonLineSearchDoesNotTerminate ε g) →
      SatisfiesNewtonLineSearchDecrease f ε x g d →
      ∃ xStar : EuclideanSpace ℝ (Fin n),
        Tendsto x atTop (nhds xStar) ∧
          xStar ∈ D ∧
          ∀ y, IsMinOn f Set.univ y ↔ y = xStar := by
  intro n f D ε x0 x g d α G hSeq hDOpen hDConvex hC2 hLower hUpper hLevelSubset
    hLevelConvex hLevelCompact hε0 hRun hDecrease
  rcases hLower with ⟨m, hm, hLower⟩
  rcases hUpper with ⟨M, hM, hUpper⟩
  rcases hRun with hFinite | hNoTerminate
  · rcases terminalIterate_mem_lowerLevelSet_of_finiteRun
        (f := f) (ε := ε) (x0 := x0) (x := x) (g := g) (d := d) (α := α) (G := G)
        hSeq hε0 hFinite hDecrease with
      ⟨kStop, hkStop, hkLevel, hkTail⟩
    refine ⟨x kStop, ?_, hLevelSubset hkLevel, ?_⟩
    · have hEventually : x =ᶠ[atTop] fun _ : ℕ ↦ x kStop := by
        refine Filter.eventually_atTop.2 ?_
        refine ⟨kStop, ?_⟩
        intro t ht
        exact hkTail t ht
      exact (tendsto_congr' hEventually).2 tendsto_const_nhds
    · intro y
      constructor
      · intro hyMin
        have hkGradNorm : ‖g kStop‖ = 0 := by
          have hkLe : ‖g kStop‖ ≤ 0 := by
            simpa [hε0] using (newtonLineSearchTerminatedAt_iff ε g kStop).1 hkStop
          have hkNonneg : 0 ≤ ‖g kStop‖ := norm_nonneg _
          linarith
        have hkGrad : ∇ f (x kStop) = 0 := by
          rw [hSeq.gradient_eq kStop]
          exact norm_eq_zero.mp hkGradNorm
        have hyLevel : y ∈ lowerLevelSetOn Set.univ f x0 := by
          refine ⟨by simp, ?_⟩
          exact (isMinOn_univ_iff.mp hyMin) x0
        have hSupport :=
          strongSupportOnLowerLevelSet
            (f := f) (D := D) (x0 := x0) (m := m) (x := x kStop) (y := y)
            hDOpen hDConvex hC2 hLevelSubset hLevelConvex hLower hkLevel hyLevel
        have hMinYX : f y ≤ f (x kStop) := (isMinOn_univ_iff.mp hyMin) (x kStop)
        have hEqNorm : ‖y - x kStop‖ = 0 := by
          have hNonneg : 0 ≤ (m / 2) * ‖y - x kStop‖ ^ (2 : ℕ) := by positivity
          rw [hkGrad, inner_zero_left, add_zero] at hSupport
          have hLeZero : (m / 2) * ‖y - x kStop‖ ^ (2 : ℕ) ≤ 0 := by
            linarith
          have hPowZero : ‖y - x kStop‖ ^ (2 : ℕ) = 0 := by
            have hmhalf_pos : 0 < m / 2 := by positivity
            nlinarith
          exact eq_zero_of_pow_eq_zero hPowZero
        exact sub_eq_zero.mp (norm_eq_zero.mp hEqNorm)
      · intro hy
        subst hy
        rw [isMinOn_univ_iff]
        intro z
        have hkGradNorm : ‖g kStop‖ = 0 := by
          have hkLe : ‖g kStop‖ ≤ 0 := by
            simpa [hε0] using (newtonLineSearchTerminatedAt_iff ε g kStop).1 hkStop
          have hkNonneg : 0 ≤ ‖g kStop‖ := norm_nonneg _
          linarith
        have hkGrad : ∇ f (x kStop) = 0 := by
          rw [hSeq.gradient_eq kStop]
          exact norm_eq_zero.mp hkGradNorm
        by_cases hzLevel : z ∈ lowerLevelSetOn Set.univ f x0
        · have hSupport :=
            strongSupportOnLowerLevelSet
              (f := f) (D := D) (x0 := x0) (m := m) (x := x kStop) (y := z)
              hDOpen hDConvex hC2 hLevelSubset hLevelConvex hLower hkLevel hzLevel
          rw [hkGrad, inner_zero_left, add_zero] at hSupport
          linarith [hSupport, show 0 ≤ (m / 2) * ‖z - x kStop‖ ^ 2 by positivity]
        · have hzLt : f x0 < f z := by
            by_contra hzFail
            apply hzLevel
            exact ⟨by simp, not_lt.mp hzFail⟩
          exact le_trans hkLevel.2 hzLt.le
  · obtain ⟨xStar, hxStarLevel, hxStarMin⟩ :=
      hLevelCompact.exists_isMinOn
        ⟨x0, self_mem_newtonLowerLevelSet (x0 := x0)⟩
        ((hC2.continuousOn).mono hLevelSubset)
    have hGradTendsto :
        Tendsto (fun k : ℕ ↦ ‖∇ f (x k)‖) atTop (nhds (0 : ℝ)) :=
      newtonSequence_gradient_tendsto_zero
        (n := n) (f := f) (D := D) (ε := ε) (x0 := x0) (x := x) (g := g) (d := d)
        (α := α) (G := G)
        hSeq hDOpen hDConvex hC2
        ⟨m, hm, hLower⟩ ⟨M, hM, hUpper⟩ hLevelSubset hLevelConvex hε0
        (Or.inr hNoTerminate) hDecrease
    have hDistBound :
        ∀ k : ℕ, ‖x k - xStar‖ ≤ (2 / m) * ‖∇ f (x k)‖ := by
      intro k
      have hkLevel :
          x k ∈ lowerLevelSetOn Set.univ f x0 :=
        iterate_mem_lowerLevelSet_of_doesNotTerminate
          (f := f) (ε := ε) (x0 := x0) (x := x) (g := g) (d := d) (α := α) (G := G)
          hSeq hε0 hNoTerminate hDecrease k
      exact
        distToLowerLevelMinimizer_le_two_div_mul_gradientNorm
          (f := f) (D := D) (x0 := x0) (x := x k) (xStar := xStar) (m := m)
          hm hDOpen hDConvex hC2 hLevelSubset hLevelConvex hLower hxStarLevel hxStarMin hkLevel
    have hScaledGrad :
        Tendsto (fun k : ℕ ↦ (2 / m) * ‖∇ f (x k)‖) atTop (nhds (0 : ℝ)) := by
      simpa using (tendsto_const_nhds.mul hGradTendsto)
    have hDistTendsto :
        Tendsto (fun k : ℕ ↦ ‖x k - xStar‖) atTop (nhds (0 : ℝ)) := by
      refine squeeze_zero (fun k ↦ norm_nonneg _) hDistBound hScaledGrad
    have hXTendsto : Tendsto x atTop (nhds xStar) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      simpa using hDistTendsto
    refine ⟨xStar, hXTendsto, hLevelSubset hxStarLevel, ?_⟩
    intro y
    constructor
    · intro hyMin
      have hyLevel : y ∈ lowerLevelSetOn Set.univ f x0 := by
        refine ⟨by simp, ?_⟩
        exact (isMinOn_univ_iff.mp hyMin) x0
      have hyD : y ∈ D := hLevelSubset hyLevel
      have hyDiff : DifferentiableAt ℝ f y :=
        (hC2.contDiffAt (hDOpen.mem_nhds hyD)).differentiableAt (by norm_num)
      have hyGradZero : ∇ f y = 0 := by
        exact
          gradient_eq_zero_of_isLocalMinOn Set.univ f y
            isOpen_univ (by simp) hyDiff hyMin.localize
      have hSupport :=
        strongSupportOnLowerLevelSet
          (f := f) (D := D) (x0 := x0) (m := m) (x := y) (y := xStar)
          hDOpen hDConvex hC2 hLevelSubset hLevelConvex hLower hyLevel hxStarLevel
      have hMinYX : f xStar ≤ f y := @hxStarMin y hyLevel
      have hEqNorm : ‖xStar - y‖ = 0 := by
        have hNonneg : 0 ≤ (m / 2) * ‖xStar - y‖ ^ (2 : ℕ) := by positivity
        rw [hyGradZero, inner_zero_left, add_zero] at hSupport
        have hLeZero : (m / 2) * ‖xStar - y‖ ^ (2 : ℕ) ≤ 0 := by
          linarith
        have hPowZero : ‖xStar - y‖ ^ (2 : ℕ) = 0 := by
          have hmhalf_pos : 0 < m / 2 := by positivity
          nlinarith
        exact eq_zero_of_pow_eq_zero hPowZero
      exact (sub_eq_zero.mp (norm_eq_zero.mp hEqNorm)).symm
    · intro hy
      subst hy
      rw [isMinOn_univ_iff]
      intro z
      by_cases hzLevel : z ∈ lowerLevelSetOn Set.univ f x0
      · exact @hxStarMin z hzLevel
      · have hzLt : f x0 < f z := by
          by_contra hzFail
          apply hzLevel
          exact ⟨by simp, not_lt.mp hzFail⟩
        exact le_trans hxStarLevel.2 hzLt.le

end NewtonMethod
