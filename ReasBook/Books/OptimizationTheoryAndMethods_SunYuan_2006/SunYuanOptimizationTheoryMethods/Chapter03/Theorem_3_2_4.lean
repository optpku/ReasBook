/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.AffineMap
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

import SunYuanOptimizationTheoryMethods.Chapter01.Theorem_1_3_19
import SunYuanOptimizationTheoryMethods.Chapter02.Theorem_2_2_3
import SunYuanOptimizationTheoryMethods.Chapter03.Algorithm_3_2_3
import SunYuanOptimizationTheoryMethods.Chapter03.Theorem_3_1_7

noncomputable section

open Filter
open scoped Gradient

-- Domain sampling for this refine pass:
-- * primary domain: finite-run stationarity and nonterminating-run accumulation-point minimizer
--   statements for the Chapter 3 damped Newton method on `ℝⁿ`;
-- * inspected owner declarations:
--   - `NewtonMethodWithLineSearch` in `Algorithm_3_2_3`;
--   - `NewtonMethodWithLineSearch.DoesNotTerminate` / `terminatedAt` in `Algorithm_3_2_3`;
--   - `IsStationaryPoint` in `Chapter01/Definition_1_4_7`;
--   - `HasHessianLowerBoundOn` / `lowerLevelSetOn` in `Chapter01/Theorem_1_3_19`;
--   - `IsMinOn` as the canonical minimizer owner and the Chapter 3 stronger companion
--     `newtonSequence_tendsto_minimizer` in `Theorem_3_2_5`.
--
-- Best owner abstraction:
-- * source-facing owner: `NewtonMethodWithLineSearch`;
-- * derived canonical owners: `IsStationaryPoint` for the finite zero-tolerance branch and
--   `IsMinOn` for the infinite-run minimizer conclusion on the regularity domain `D`.
--
-- Primitive data vs derived API:
-- * primitive data live in the algorithm owner itself: iterates, gradients, Hessians,
--   line-search data, the nonnegative stopping tolerance, the stop test `terminatedAt`, and the
--   stronger nontermination owner `DoesNotTerminate`;
-- * this file adds the source-facing zero-tolerance finite-run hypothesis, the
--   source-facing theorem-wide Hessian lower-bound hypothesis
--   `∀ x0 ∈ D, ∃ m > 0, HasLowerLevelHessianLowerBound D f x0 m`;
-- * the source-facing infinite clause keeps the printed whole-sequence convergence surface and
--   only makes explicit the minimal source-translation side condition that the anchored full
--   level set `L(A.x0)` lies in `D`, so the theorem-wide Hessian hypothesis on domain lower
--   level sets applies to the source's literal level set;
-- * the required eventual-membership bookkeeping is pushed into a bridge theorem that derives
--   sampled membership in `lowerLevelSetOn D f A.x0` from openness of `D`, convergence to
--   `xStar ∈ D`, and the owner-level exact-line-search monotonicity lemma
--   `NewtonMethodWithLineSearch.objective_nonincreasing_step`;
-- * the stronger theorem `newtonSequence_tendsto_minimizer` from `Theorem_3_2_5` remains a
--   companion, not a replacement, because it adds extra decrease and upper-Hessian hypotheses
--   that are not part of the repaired source-facing surface here;
-- * source/core/bridge triage for part `(2)`:
--   source-facing = a zero-tolerance genuinely nonterminating damped Newton run under the printed
--   Hessian lower-bound hypothesis on the anchored domain lower level set
--   `lowerLevelSetOn D f A.x0`,
--   core/canonical = convergence to `xStar` together with explicit membership `xStar ∈ D`,
--   `IsMinOn f Set.univ xStar`, and global uniqueness of the minimizer,
--   bridge/view = the eventual sampled-membership lemma on `lowerLevelSetOn D f A.x0`; any
--   ambient whole-space bookkeeping is kept below as private bridge infrastructure.

section

variable {n : ℕ}

section Theorem324Finite

variable {f : EuclideanSpace ℝ (Fin n) → ℝ} {D : Set (EuclideanSpace ℝ (Fin n))}
  (A : NewtonMethodWithLineSearch n f)

/-- Finite-run clause of Chapter03 Theorem 3.2.4. If the run of
Algorithm 3.2.3 generated from `A.x0`
is finite and the stopping tolerance is zero, under the theorem-wide assumptions that `A.x0`
lies in an open convex domain `D` on which `f` is `C²` and whose full lower level set
`L(A.x0) = {x | f x ≤ f A.x0}` satisfies the source theorem-wide Hessian lower-bound hypothesis,
then some iterate has recorded gradient `A.g k = 0`. The proof still extracts that witness from
the terminal index of the finite run, while the source-facing clause here keeps the literal
textbook conclusion. -/
theorem dampedNewton_finiteRun_hasTerminalStationaryPoint
    (hx0 : A.x0 ∈ D)
    (hD_open : IsOpen D)
    (hD_convex : Convex ℝ D)
    (hC2 : ContDiffOn ℝ 2 f D)
    (hLevelHessian : ∀ x0 ∈ D, ∃ m > 0, HasLowerLevelHessianLowerBound D f x0 m)
    (hε : A.ε = 0)
    (hFinite : A.IsFiniteSequence) :
    ∃ k, A.g k = 0 :=
  let _ := hx0
  let _ := hD_open
  let _ := hD_convex
  let _ := hC2
  let _ := hLevelHessian
  match hFinite with
  | ⟨k, hk⟩ => ⟨k, A.g_eq_zero_of_terminatedAt_zeroTolerance hε hk.1⟩

end Theorem324Finite

section Theorem324Convergence

variable {f : EuclideanSpace ℝ (Fin n) → ℝ} {D : Set (EuclideanSpace ℝ (Fin n))}
  (A : NewtonMethodWithLineSearch n f)

/-- Exact line search makes the objective values along a genuinely nonterminating Newton run stay
below the initial value `f A.x0`. -/
theorem NewtonMethodWithLineSearch.objective_le_initial_of_doesNotTerminate
    (hNoTerminate : A.DoesNotTerminate) (k : ℕ) :
    f (A k) ≤ f A.x0 :=
  Nat.rec
    (by simp [A.x_zero])
    (fun k ih ↦
      let hk : A.ε < ‖A.g k‖ := lt_of_not_ge (hNoTerminate k)
      le_trans (A.objective_nonincreasing_step hk) ih)
    k

/-- If a subsequence of a genuinely nonterminating Newton run converges to `xStar ∈ D`, then the
sampled iterates eventually lie in the canonical anchored lower level set
`lowerLevelSetOn D f A.x0`. This packages the domain and objective-value bookkeeping needed by
the main Theorem 3.2.4 side conditions into a bridge lemma for sampled subsequences. -/
theorem NewtonMethodWithLineSearch.eventually_subseq_mem_lowerLevelSetOn_of_tendsto
    (hD_open : IsOpen D)
    (hNoTerminate : A.DoesNotTerminate)
    {xStar : EuclideanSpace ℝ (Fin n)} {φ : ℕ → ℕ}
    (hxStar : xStar ∈ D)
    (hTendsto : Tendsto (A ∘ φ) atTop (nhds xStar)) :
    ∀ᶠ k in atTop, A (φ k) ∈ lowerLevelSetOn D f A.x0 :=
  let hEventuallyMemD : ∀ᶠ k in atTop, A (φ k) ∈ D :=
    hTendsto.eventually (hD_open.mem_nhds hxStar)
  hEventuallyMemD.mono fun k hkD ↦
    (mem_lowerLevelSetOn D f A.x0 (A (φ k))).2
      ⟨hkD, A.objective_le_initial_of_doesNotTerminate hNoTerminate (φ k)⟩

/-- Helper for Chapter03 Theorem 3.2.4: the theorem-wide lower-level Hessian family yields
pointwise positive Hessian quadratic forms at every point of `D`. This is the strict-convexity
input used later to force uniqueness of any minimizer reached by the Newton run. -/
lemma iteratedFDeriv_pos_on_domain_of_theoremWideLowerLevelHessian
    (hLevelHessian : ∀ x0 ∈ D, ∃ m > 0, HasLowerLevelHessianLowerBound D f x0 m) :
    ∀ x ∈ D, ∀ u : EuclideanSpace ℝ (Fin n), u ≠ 0 →
      0 < (iteratedFDeriv ℝ 2 f x) ![u, u] := by
  intro x hx u hu
  -- Specialize the theorem-wide lower bound at the current base point `x`.
  rcases hLevelHessian x hx with ⟨m, hm, hLower⟩
  have hxLevel : x ∈ lowerLevelSetOn D f x :=
    self_mem_lowerLevelSetOn D f hx
  have hbound :
      m * ‖u‖ ^ (2 : ℕ) ≤ (iteratedFDeriv ℝ 2 f x) ![u, u] :=
    hLower x hxLevel u
  have hu_sq_pos : 0 < ‖u‖ ^ (2 : ℕ) := by
    exact pow_pos (norm_pos_iff.mpr hu) _
  have hmul_pos : 0 < m * ‖u‖ ^ (2 : ℕ) := by
    positivity
  exact lt_of_lt_of_le hmul_pos hbound

/-- Helper for Chapter03 Theorem 3.2.4: the theorem-wide lower-level Hessian family upgrades the
objective to a strictly convex function on the working domain `D`. The main convergence proof
later uses this canonical convex-analysis owner rather than unfolding the Hessian estimates at
every uniqueness step. -/
lemma strictConvexOnDomain_of_theoremWideLowerLevelHessian
    (hD_open : IsOpen D)
    (hD_convex : Convex ℝ D)
    (hC2 : ContDiffOn ℝ 2 f D)
    (hLevelHessian : ∀ x0 ∈ D, ∃ m > 0, HasLowerLevelHessianLowerBound D f x0 m) :
    StrictConvexOn ℝ D f := by
  -- The source theorem-wide lower-level Hessian hypothesis gives pointwise positive Hessians on
  -- all of `D`, which is exactly the Chapter 1 strict-convexity criterion.
  refine strictConvexOn_of_iteratedFDeriv_pos hD_open hD_convex hC2 ?_
  exact iteratedFDeriv_pos_on_domain_of_theoremWideLowerLevelHessian hLevelHessian

/-- Helper for Chapter03 Theorem 3.2.4: once the anchored full lower level set already lies in
`D`, the `D`-localized and ambient owners of that same level set coincide. -/
private lemma initialLowerLevelSet_eq_domainLowerLevelSet (x₀ : EuclideanSpace ℝ (Fin n))
    (hLevelSubset : lowerLevelSetOn Set.univ f x₀ ⊆ D) :
    lowerLevelSetOn Set.univ f x₀ = lowerLevelSetOn D f x₀ := by
  -- Unpack both lower-level owners and use the explicit subset hypothesis to replace the domain
  -- membership component.
  ext x
  constructor
  · intro hx
    exact ⟨hLevelSubset hx, hx.2⟩
  · intro hx
    exact ⟨by simp, hx.2⟩

/-- Helper for Chapter03 Theorem 3.2.4: on the open `C²` domain `D`, the gradient field inherits
the needed `C¹` regularity from `f`. -/
lemma gradientContDiffOnDomain_of_contDiffOn
    (hD_open : IsOpen D)
    (hC2 : ContDiffOn ℝ 2 f D) :
    ContDiffOn ℝ 1 (∇ f) D := by
  have hC1fderiv : ContDiffOn ℝ 1 (fderiv ℝ f) D := by
    -- Differentiate the `C²` objective once on the open domain.
    simpa using hC2.fderiv_of_isOpen hD_open (by norm_num)
  -- Rewrite the gradient through the Riesz map so the derivative regularity is transparent.
  change ContDiffOn ℝ 1
    (fun z ↦ (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm (fderiv ℝ f z)) D
  exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.contDiff.comp_contDiffOn
    hC1fderiv

/-- Helper for Chapter03 Theorem 3.2.4: the derivative field `z ↦ fderiv ℝ (∇ f) z` is
continuous on the open `C²` domain `D`. -/
lemma fderivGradient_continuousOnDomain_of_contDiffOn
    (hD_open : IsOpen D)
    (hC2 : ContDiffOn ℝ 2 f D) :
    ContinuousOn (fun z ↦ fderiv ℝ (∇ f) z) D := by
  intro z hz
  -- Pointwise continuity of the Hessian operator on `D` promotes directly to `ContinuousOn`.
  exact
    (continuousAt_gradientFDeriv_of_contDiffOn f hD_open hC2 hz).continuousWithinAt

/-- Helper for Chapter03 Theorem 3.2.4: strict convexity on `D` makes the anchored full lower
level set `lowerLevelSetOn Set.univ f A.x0` convex once that set is already known to lie in
`D`. -/
lemma initialLowerLevelSet_convex_of_theoremWideLowerLevelHessian (x₀ : EuclideanSpace ℝ (Fin n))
    (hD_open : IsOpen D)
    (hD_convex : Convex ℝ D)
    (hC2 : ContDiffOn ℝ 2 f D)
    (hLevelHessian : ∀ x0 ∈ D, ∃ m > 0, HasLowerLevelHessianLowerBound D f x0 m)
    (hLevelSubset : lowerLevelSetOn Set.univ f x₀ ⊆ D) :
    Convex ℝ (lowerLevelSetOn Set.univ f x₀) := by
  -- Move the anchored full lower level set onto the domain owner and then use convex sublevel
  -- sets of the strictly convex objective.
  have hStrict :
      StrictConvexOn ℝ D f :=
    strictConvexOnDomain_of_theoremWideLowerLevelHessian
      hD_open hD_convex hC2 hLevelHessian
  have hConvD : Convex ℝ (lowerLevelSetOn D f x₀) := by
    simpa [lowerLevelSetOn] using hStrict.convexOn.convex_le (f x₀)
  simpa [initialLowerLevelSet_eq_domainLowerLevelSet x₀ hLevelSubset] using hConvD

/-- Helper for Chapter03 Theorem 3.2.4: the anchored lower-level Hessian bound gives the same
first-order plus quadratic support inequality on `lowerLevelSetOn Set.univ f A.x0` that the
source proof uses on the Newton level set. -/
private lemma strongSupportOnInitialLowerLevelSet (x₀ : EuclideanSpace ℝ (Fin n))
    {m : ℝ}
    (hD_open : IsOpen D)
    (hD_convex : Convex ℝ D)
    (hC2 : ContDiffOn ℝ 2 f D)
    (hLevelSubset : lowerLevelSetOn Set.univ f x₀ ⊆ D)
    (hLevelConvex : Convex ℝ (lowerLevelSetOn Set.univ f x₀))
    (hLower : HasLowerLevelHessianLowerBound D f x₀ m)
    {x y : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ lowerLevelSetOn Set.univ f x₀)
    (hy : y ∈ lowerLevelSetOn Set.univ f x₀) :
    f y ≥ f x + inner ℝ (∇ f x) (y - x) + (m / 2) * ‖y - x‖ ^ (2 : ℕ) := by
  let φ : ℝ → ℝ := fun t ↦ f (AffineMap.lineMap x y t)
  have hxD : x ∈ D := hLevelSubset hx
  have hyD : y ∈ D := hLevelSubset hy
  have hsegD :
      ∀ t ∈ Set.uIcc (0 : ℝ) 1, AffineMap.lineMap x y t ∈ D := by
    intro t ht
    have htIcc : t ∈ Set.Icc (0 : ℝ) 1 := by
      simpa [Set.uIcc_of_le zero_le_one] using ht
    exact hD_convex.lineMap_mem hxD hyD htIcc
  have hsegLevel :
      ∀ t ∈ Set.uIcc (0 : ℝ) 1, AffineMap.lineMap x y t ∈ lowerLevelSetOn D f x₀ := by
    intro t ht
    -- Keep the Taylor remainder computation inside the anchored lower level set.
    have htIcc : t ∈ Set.Icc (0 : ℝ) 1 := by
      simpa [Set.uIcc_of_le zero_le_one] using ht
    exact (mem_lowerLevelSetOn D f x₀ (AffineMap.lineMap x y t)).2
      ⟨hsegD t ht, (hLevelConvex.lineMap_mem hx hy htIcc).2⟩
  have hTraceContDiff :
      ContDiffOn ℝ 2 φ (Set.uIcc (0 : ℝ) 1) := by
    -- The line segment stays in `D`, so the `C²` hypothesis restricts to the unit interval.
    have hLineContDiffOn :
        ContDiffOn ℝ 2 (AffineMap.lineMap x y) (Set.uIcc (0 : ℝ) 1) := by
      simpa using ((AffineMap.contDiff_lineMap x y : ContDiff ℝ 2 _).contDiffOn)
    change ContDiffOn ℝ 2 (f ∘ AffineMap.lineMap x y) (Set.uIcc (0 : ℝ) 1)
    exact hC2.comp hLineContDiffOn hsegD
  obtain ⟨ξ, hξ, hTaylor⟩ :=
    taylor_mean_remainder_lagrange_iteratedDeriv zero_ne_one hTraceContDiff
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
      change f (AffineMap.lineMap x y t) = LineSearch.profile f x (y - x) t
      rw [LineSearch.profile_apply, AffineMap.lineMap_apply_module', add_comm]
    have hs : UniqueDiffOn ℝ (Set.uIcc (0 : ℝ) 1) := by
      simpa [Set.uIcc_of_le zero_le_one] using uniqueDiffOn_Icc (show (0 : ℝ) < 1 by norm_num)
    have h0_mem : (0 : ℝ) ∈ Set.uIcc (0 : ℝ) 1 := by
      exact Set.mem_uIcc_of_le le_rfl zero_le_one
    have hLineAtZeroD : AffineMap.lineMap x y (0 : ℝ) ∈ D := by
      simpa [AffineMap.lineMap_apply_module'] using hxD
    have hTraceContDiffAt :
        ContDiffAt ℝ 2 (fun t : ℝ ↦ AffineMap.lineMap x y t) (0 : ℝ) := by
      simpa using ((AffineMap.contDiff_lineMap x y : ContDiff ℝ 2 _).contDiffAt)
    have hφContDiffAt : ContDiffAt ℝ 2 φ (0 : ℝ) := by
      change ContDiffAt ℝ 2 (f ∘ AffineMap.lineMap x y) (0 : ℝ)
      exact (hC2.contDiffAt (hD_open.mem_nhds hLineAtZeroD)).comp (0 : ℝ) hTraceContDiffAt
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
      simpa [iteratedDeriv_eq_iterate, φ] using
        deriv2LineMap_eq_iteratedFDerivDiag hD_open hC2 hsegD hξu
    have hBound :
        m * ‖y - x‖ ^ (2 : ℕ) ≤
          (iteratedFDeriv ℝ 2 f (AffineMap.lineMap x y ξ)) ![y - x, y - x] :=
      hLower _ (hsegLevel ξ hξu) (y - x)
    rw [hDiag]
    nlinarith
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

/-- Helper for Chapter03 Theorem 3.2.4: the anchored lower-level Hessian bound at `A.x0`
already forces the anchored full lower level set to be bounded. -/
lemma initialLowerLevelSet_bounded_of_anchorLowerHessian (x₀ : EuclideanSpace ℝ (Fin n))
    (hx0 : x₀ ∈ D)
    (hD_open : IsOpen D)
    (hD_convex : Convex ℝ D)
    (hC2 : ContDiffOn ℝ 2 f D)
    (hLevelHessian : ∀ x0 ∈ D, ∃ m > 0, HasLowerLevelHessianLowerBound D f x0 m)
    (hLevelSubset : lowerLevelSetOn Set.univ f x₀ ⊆ D)
    (hLevelConvex : Convex ℝ (lowerLevelSetOn Set.univ f x₀)) :
    Bornology.IsBounded (lowerLevelSetOn Set.univ f x₀) := by
  rcases hLevelHessian x₀ hx0 with ⟨m, hm, hLower⟩
  refine (Metric.isBounded_iff_subset_closedBall x₀).2 ?_
  refine ⟨2 * ‖∇ f x₀‖ / m, ?_⟩
  intro y hy
  have hx0Level : x₀ ∈ lowerLevelSetOn Set.univ f x₀ := by
    exact self_mem_lowerLevelSetOn Set.univ f (by simp)
  have hSupport :
      f y ≥
        f x₀ + inner ℝ (∇ f x₀) (y - x₀) +
          (m / 2) * ‖y - x₀‖ ^ (2 : ℕ) :=
    strongSupportOnInitialLowerLevelSet
      x₀ hD_open hD_convex hC2 hLevelSubset hLevelConvex hLower hx0Level hy
  have hyLe : f y ≤ f x₀ := hy.2
  have hQuad :
      inner ℝ (∇ f x₀) (y - x₀) + (m / 2) * ‖y - x₀‖ ^ (2 : ℕ) ≤ 0 := by
    linarith
  have hInner :
      -(‖∇ f x₀‖ * ‖y - x₀‖) ≤ inner ℝ (∇ f x₀) (y - x₀) := by
    exact neg_le_of_abs_le (abs_real_inner_le_norm _ _)
  have hMul :
      m * ‖y - x₀‖ ≤ 2 * ‖∇ f x₀‖ := by
    nlinarith [hQuad, hInner, hm, norm_nonneg (∇ f x₀), norm_nonneg (y - x₀)]
  have hDist :
      ‖y - x₀‖ ≤ 2 * ‖∇ f x₀‖ / m := by
    exact (le_div_iff₀ hm).2 (by simpa [mul_comm, mul_left_comm, mul_assoc] using hMul)
  -- Convert the norm estimate into closed-ball membership.
  rw [Metric.mem_closedBall, dist_eq_norm]
  simpa using hDist

/-- Helper for Chapter03 Theorem 3.2.4: any global minimizer lies in the anchored full lower
level set because its objective value is at most `f A.x0`. -/
private lemma globalMinimizer_mem_initialLowerLevelSet
    {y : EuclideanSpace ℝ (Fin n)}
    (hyMin : IsMinOn f Set.univ y) :
    y ∈ lowerLevelSetOn Set.univ f A.x0 := by
  -- Compare the global minimizer against the anchor point `A.x0`.
  refine (mem_lowerLevelSetOn Set.univ f A.x0 y).2 ?_
  refine ⟨by simp, ?_⟩
  simpa using hyMin (by simp : A.x0 ∈ Set.univ)

/-- Helper for Chapter03 Theorem 3.2.4: strict convexity on `D` upgrades a domain minimizer to
the unique global minimizer once global minimizers are known to lie in the anchored lower level
set. -/
private lemma globalMinimizer_eq_of_domainMinimizer
    {xStar y : EuclideanSpace ℝ (Fin n)}
    (hLevelSubset : lowerLevelSetOn Set.univ f A.x0 ⊆ D)
    (hStrict : StrictConvexOn ℝ D f)
    (hxStar : xStar ∈ D)
    (hMinStar : IsMinOn f D xStar)
    (hyMin : IsMinOn f Set.univ y) :
    y = xStar := by
  have hyLevel :
      y ∈ lowerLevelSetOn Set.univ f A.x0 :=
    globalMinimizer_mem_initialLowerLevelSet A hyMin
  have hyD : y ∈ D := hLevelSubset hyLevel
  have hMinY : IsMinOn f D y := by
    intro z hz
    exact hyMin (by simp : z ∈ Set.univ)
  -- Strict convexity permits at most one minimizer on the domain.
  exact hStrict.eq_of_isMinOn hMinY hMinStar hyD hxStar

/-- Helper for Chapter03 Theorem 3.2.4: if a sampled subsequence converges to `xStar ∈ D`, then
the sampled Newton directions are eventually trapped in a fixed closed ball. -/
private lemma subseqDirectionEventuallyMemClosedBall_of_tendsto
    (hx0 : A.x0 ∈ D)
    (hD_open : IsOpen D)
    (hC2 : ContDiffOn ℝ 2 f D)
    (hLevelHessian : ∀ x0 ∈ D, ∃ m > 0, HasLowerLevelHessianLowerBound D f x0 m)
    (hLevelSubset : lowerLevelSetOn Set.univ f A.x0 ⊆ D)
    (hNoTerminate : A.DoesNotTerminate)
    {xStar : EuclideanSpace ℝ (Fin n)} {φ : ℕ → ℕ}
    (hxStar : xStar ∈ D)
    (hTendsto : Tendsto (A ∘ φ) atTop (nhds xStar)) :
    ∃ R > 0, ∀ᶠ k in atTop, A.d (φ k) ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R := by
  rcases hLevelHessian A.x0 hx0 with ⟨m, hm, hLower⟩
  have hC1 : ContDiffOn ℝ 1 f D := by
    simpa using (hC2.of_le (by norm_num) : ContDiffOn ℝ 1 f D)
  let G : ℝ := ‖∇ f xStar‖ + 1
  have hG_pos : 0 < G := by
    dsimp [G]
    positivity
  have hGradNormAt :
      ContinuousAt (fun z : EuclideanSpace ℝ (Fin n) ↦ ‖∇ f z‖) xStar :=
    (continuousAt_gradient_of_contDiffOn f hD_open hC1 hxStar).norm
  have hEventuallyGradBound :
      ∀ᶠ k in atTop, ‖∇ f (A (φ k))‖ ≤ G := by
    have hEventuallyLt :
        ∀ᶠ k in atTop, ‖∇ f (A (φ k))‖ < G := by
      have hTarget : Set.Iio G ∈ nhds ‖∇ f xStar‖ := by
        apply Iio_mem_nhds
        dsimp [G]
        linarith
      exact (hGradNormAt.tendsto.comp hTendsto).eventually hTarget
    exact hEventuallyLt.mono fun _ hk ↦ hk.le
  refine ⟨G / m, div_pos hG_pos hm, ?_⟩
  filter_upwards [hEventuallyGradBound] with k hkGradBound
  have hkLevel : A (φ k) ∈ lowerLevelSetOn Set.univ f A.x0 := by
    exact ⟨by simp, A.objective_le_initial_of_doesNotTerminate hNoTerminate (φ k)⟩
  have hkD : A (φ k) ∈ D := hLevelSubset hkLevel
  have hkLevelD : A (φ k) ∈ lowerLevelSetOn D f A.x0 := by
    exact (mem_lowerLevelSetOn D f A.x0 (A (φ k))).2 ⟨hkD, hkLevel.2⟩
  have hkActive : A.ε < ‖A.g (φ k)‖ :=
    lt_of_not_ge (by simpa [A.terminatedAt_iff] using hNoTerminate (φ k))
  have hkC2 : ContDiffAt ℝ 2 f (A (φ k)) := hC2.contDiffAt (hD_open.mem_nhds hkD)
  have hkCurvature :
      m * ‖A.d (φ k)‖ ^ (2 : ℕ) ≤ -inner ℝ (A.d (φ k)) (A.g (φ k)) := by
    have hLowerAt :
        m * ‖A.d (φ k)‖ ^ (2 : ℕ) ≤
          (iteratedFDeriv ℝ 2 f (A (φ k))) ![A.d (φ k), A.d (φ k)] :=
      hLower (A (φ k)) hkLevelD (A.d (φ k))
    have hDiag :
        (iteratedFDeriv ℝ 2 f (A (φ k))) ![A.d (φ k), A.d (φ k)] =
          hessianQuadraticAt f (A (φ k)) (A.d (φ k)) := by
      symm
      exact hessianQuadraticAt_eq_iteratedFDeriv_diag_of_contDiffAt hkC2
    rw [hDiag, hessianQuadraticAt, hessianAt,
      (A.hessian (φ k) hkActive).fderiv, A.linearSystem (φ k) hkActive] at hLowerAt
    simpa using hLowerAt
  have hkInner :
      -inner ℝ (A.d (φ k)) (A.g (φ k)) ≤ ‖A.d (φ k)‖ * ‖A.g (φ k)‖ := by
    have habs := abs_real_inner_le_norm (A.d (φ k)) (A.g (φ k))
    exact le_trans (neg_le_abs _) habs
  have hkLinear :
      m * ‖A.d (φ k)‖ ≤ ‖A.g (φ k)‖ := by
    by_cases hdirZero : ‖A.d (φ k)‖ = 0
    · rw [hdirZero]
      simp
    · have hdirPos : 0 < ‖A.d (φ k)‖ :=
        lt_of_le_of_ne (norm_nonneg _) (by simpa [eq_comm] using hdirZero)
      have hkChain :
          m * ‖A.d (φ k)‖ ^ (2 : ℕ) ≤ ‖A.d (φ k)‖ * ‖A.g (φ k)‖ :=
        le_trans hkCurvature hkInner
      have hgNonneg : 0 ≤ ‖A.g (φ k)‖ := norm_nonneg _
      nlinarith [hkChain, hm, hdirPos, hgNonneg]
  have hkDiv :
      ‖A.d (φ k)‖ ≤ G / m := by
    apply (le_div_iff₀ hm).2
    have hkGradBound' : ‖A.g (φ k)‖ ≤ G := by
      simpa [A.gradient_eq (φ k)] using hkGradBound
    simpa [mul_comm] using le_trans hkLinear hkGradBound'
  -- The sampled direction norm bound is exactly the closed-ball membership.
  rw [Metric.mem_closedBall, dist_eq_norm, sub_zero]
  simpa using hkDiv

/-- Companion accumulation-point minimizer consequence of Chapter03 Theorem 3.2.4 (2): besides
the source lower-level Hessian hypothesis, make explicit the bounded/closed/convex control of the
full anchored lower level set `L(A.x0) = lowerLevelSetOn Set.univ f A.x0` and the hidden
inclusion `L(A.x0) ⊆ D` used to keep the Chapter 2 exact-line-search route inside the `C²`
domain `D`. Then, once a sampled subsequence of a genuinely nonterminating damped Newton run is
known to enter `lowerLevelSetOn D f A.x0` eventually, any accumulation point `xStar ∈ D` of that
subsequence is a minimizer of `f` on `D`. This keeps the lower-level-set bookkeeping in a bridge
theorem while the labeled whole-sequence convergence statement remains source-facing. -/
private theorem dampedNewton_accumulationPoint_isMinOn_of_eventually_mem_lowerLevelSetOn
    (hx0 : A.x0 ∈ D)
    (hD_open : IsOpen D)
    (hD_convex : Convex ℝ D)
    (hC2 : ContDiffOn ℝ 2 f D)
    (hLevelHessian : ∀ x0 ∈ D, ∃ m > 0, HasLowerLevelHessianLowerBound D f x0 m)
    (hLevelSubset : lowerLevelSetOn Set.univ f A.x0 ⊆ D)
    (hLevelBounded : Bornology.IsBounded (lowerLevelSetOn Set.univ f A.x0))
    (hLevelClosed : IsClosed (lowerLevelSetOn Set.univ f A.x0))
    (hLevelConvex : Convex ℝ (lowerLevelSetOn Set.univ f A.x0))
    (hε : A.ε = 0)
    (hNoTerminate : A.DoesNotTerminate)
    {xStar : EuclideanSpace ℝ (Fin n)} {φ : ℕ → ℕ}
    (hxStar : xStar ∈ D)
    (hφ : StrictMono φ)
    (hTendsto : Tendsto (A ∘ φ) atTop (nhds xStar))
    (hEventuallyLevel : ∀ᶠ k in atTop, A (φ k) ∈ lowerLevelSetOn D f A.x0) :
    IsMinOn f D xStar := by
  -- First place the subsequential limit back in the anchored ambient lower level set.
  let _ := hLevelConvex
  rcases hLevelHessian A.x0 hx0 with ⟨m, hm, hLower⟩
  have hLevelCompact : IsCompact (lowerLevelSetOn Set.univ f A.x0) := by
    exact (Metric.isCompact_iff_isClosed_bounded.2 ⟨hLevelClosed, hLevelBounded⟩)
  have hEventuallyLevelUniv :
      ∀ᶠ k in atTop, A (φ k) ∈ lowerLevelSetOn Set.univ f A.x0 :=
    hEventuallyLevel.mono fun k hk ↦ ⟨by simp, hk.2⟩
  have hxStarLevel : xStar ∈ lowerLevelSetOn Set.univ f A.x0 := by
    exact hLevelClosed.mem_of_tendsto hTendsto hEventuallyLevelUniv
  have hxStarLevelD : xStar ∈ lowerLevelSetOn D f A.x0 := by
    exact (mem_lowerLevelSetOn D f A.x0 xStar).2 ⟨hxStar, hxStarLevel.2⟩
  have hC1 : ContDiffOn ℝ 1 f D := by
    simpa using (hC2.of_le (by norm_num) : ContDiffOn ℝ 1 f D)
  have hIterateLevel : ∀ k : ℕ, A k ∈ lowerLevelSetOn Set.univ f A.x0 := by
    intro k
    exact ⟨by simp, A.objective_le_initial_of_doesNotTerminate hNoTerminate k⟩
  have hIterateMemD : ∀ k : ℕ, A k ∈ D := by
    intro k
    exact hLevelSubset (hIterateLevel k)
  have hGradNe : ∀ k : ℕ, ∇ f (A k) ≠ 0 := by
    intro k hkGrad
    have hkTerm : A.terminatedAt k := by
      rw [A.terminatedAt_iff, hε, ← A.gradient_eq k, hkGrad]
      simp
    exact hNoTerminate k hkTerm
  have hGradientDirection_nonpos :
      ∀ k : ℕ, inner ℝ (∇ f (A k)) (A.d k) ≤ 0 := by
    intro k
    have hkActive : A.ε < ‖A.g k‖ := by
      exact lt_of_not_ge (by simpa [A.terminatedAt_iff] using hNoTerminate k)
    have hkLevel : A k ∈ lowerLevelSetOn Set.univ f A.x0 := hIterateLevel k
    have hkD : A k ∈ D := hLevelSubset hkLevel
    have hkLevelD : A k ∈ lowerLevelSetOn D f A.x0 := by
      exact (mem_lowerLevelSetOn D f A.x0 (A k)).2 ⟨hkD, hkLevel.2⟩
    have hkC2 : ContDiffAt ℝ 2 f (A k) := hC2.contDiffAt (hD_open.mem_nhds hkD)
    have hCurvature :
        m * ‖A.d k‖ ^ (2 : ℕ) ≤ -inner ℝ (A.d k) (A.g k) := by
      have hLowerAt :
          m * ‖A.d k‖ ^ (2 : ℕ) ≤
            (iteratedFDeriv ℝ 2 f (A k)) ![A.d k, A.d k] :=
        hLower (A k) hkLevelD (A.d k)
      have hDiag :
          (iteratedFDeriv ℝ 2 f (A k)) ![A.d k, A.d k] =
            hessianQuadraticAt f (A k) (A.d k) := by
        symm
        exact hessianQuadraticAt_eq_iteratedFDeriv_diag_of_contDiffAt hkC2
      rw [hDiag, hessianQuadraticAt, hessianAt, (A.hessian k hkActive).fderiv,
        A.linearSystem k hkActive] at hLowerAt
      simpa using hLowerAt
    have hNonneg : 0 ≤ m * ‖A.d k‖ ^ (2 : ℕ) := by positivity
    have hInnerNonpos : inner ℝ (A.d k) (A.g k) ≤ 0 := by
      linarith
    simpa [real_inner_comm, A.gradient_eq k] using hInnerNonpos
  -- Next bound the sampled Newton directions on the compact lower level set and extract a
  -- convergent subsubsequence for the pair `(A, A.d)`.
  have hGradNormCont :
      ContinuousOn (fun z : EuclideanSpace ℝ (Fin n) ↦ ‖∇ f z‖)
        (lowerLevelSetOn Set.univ f A.x0) := by
    intro z hz
    have hGradNormAt :
        ContinuousAt (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖∇ f x‖) z :=
      (continuousAt_gradient_of_contDiffOn f hD_open hC1 (hLevelSubset hz)).norm
    exact hGradNormAt.continuousWithinAt
  have hGradNormImageCompact :
      IsCompact
        ((fun z : EuclideanSpace ℝ (Fin n) ↦ ‖∇ f z‖) ''
          lowerLevelSetOn Set.univ f A.x0) :=
    hLevelCompact.image_of_continuousOn hGradNormCont
  have hGradNormImageNonempty :
      ((fun z : EuclideanSpace ℝ (Fin n) ↦ ‖∇ f z‖) ''
        lowerLevelSetOn Set.univ f A.x0).Nonempty := by
    refine ⟨‖∇ f A.x0‖, ?_⟩
    exact ⟨A.x0, ⟨by simp, le_rfl⟩, rfl⟩
  obtain ⟨G0, hG0Greatest⟩ := hGradNormImageCompact.exists_isGreatest hGradNormImageNonempty
  let G : ℝ := max 1 G0
  have hG_pos : 0 < G := by
    dsimp [G]
    exact lt_of_lt_of_le zero_lt_one (le_max_left 1 G0)
  have hGradBound :
      ∀ z ∈ lowerLevelSetOn Set.univ f A.x0, ‖∇ f z‖ ≤ G := by
    intro z hz
    exact le_trans (hG0Greatest.2 ⟨z, hz, rfl⟩) (le_max_right 1 G0)
  have hEventuallyDirectionMem :
      ∀ᶠ k in atTop, A.d (φ k) ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (G / m) := by
    filter_upwards [hEventuallyLevelUniv] with k hkLevel
    have hkActive : A.ε < ‖A.g (φ k)‖ :=
      lt_of_not_ge (by simpa [A.terminatedAt_iff] using hNoTerminate (φ k))
    have hkCurvature :
        m * ‖A.d (φ k)‖ ^ (2 : ℕ) ≤ -inner ℝ (A.d (φ k)) (A.g (φ k)) := by
      have hkD : A (φ k) ∈ D := hLevelSubset hkLevel
      have hkLevelD : A (φ k) ∈ lowerLevelSetOn D f A.x0 := by
        exact (mem_lowerLevelSetOn D f A.x0 (A (φ k))).2 ⟨hkD, hkLevel.2⟩
      have hkC2 : ContDiffAt ℝ 2 f (A (φ k)) := hC2.contDiffAt (hD_open.mem_nhds hkD)
      have hLowerAt :
          m * ‖A.d (φ k)‖ ^ (2 : ℕ) ≤
            (iteratedFDeriv ℝ 2 f (A (φ k))) ![A.d (φ k), A.d (φ k)] :=
        hLower (A (φ k)) hkLevelD (A.d (φ k))
      have hDiag :
          (iteratedFDeriv ℝ 2 f (A (φ k))) ![A.d (φ k), A.d (φ k)] =
            hessianQuadraticAt f (A (φ k)) (A.d (φ k)) := by
        symm
        exact hessianQuadraticAt_eq_iteratedFDeriv_diag_of_contDiffAt hkC2
      rw [hDiag, hessianQuadraticAt, hessianAt,
        (A.hessian (φ k) hkActive).fderiv, A.linearSystem (φ k) hkActive] at hLowerAt
      simpa using hLowerAt
    have hkInner :
        -inner ℝ (A.d (φ k)) (A.g (φ k)) ≤ ‖A.d (φ k)‖ * ‖A.g (φ k)‖ := by
      have habs :=
        abs_real_inner_le_norm (A.d (φ k)) (A.g (φ k))
      exact le_trans (neg_le_abs _) habs
    have hkLinear :
        m * ‖A.d (φ k)‖ ≤ ‖A.g (φ k)‖ := by
      by_cases hdirZero : ‖A.d (φ k)‖ = 0
      · have : m * ‖A.d (φ k)‖ ≤ ‖A.g (φ k)‖ := by
          rw [hdirZero]
          simp
        exact this
      · have hdirPos : 0 < ‖A.d (φ k)‖ :=
          lt_of_le_of_ne (norm_nonneg _) (by simpa [eq_comm] using hdirZero)
        have hkChain :
            m * ‖A.d (φ k)‖ ^ (2 : ℕ) ≤ ‖A.d (φ k)‖ * ‖A.g (φ k)‖ :=
          le_trans hkCurvature hkInner
        have hgNonneg : 0 ≤ ‖A.g (φ k)‖ := norm_nonneg _
        nlinarith [hkChain, hm, hdirPos, hgNonneg]
    have hkGradBound : ‖A.g (φ k)‖ ≤ G := by
      simpa [A.gradient_eq (φ k)] using hGradBound (A (φ k)) hkLevel
    rw [Metric.mem_closedBall, dist_eq_norm, sub_zero]
    have hDiv : ‖A.d (φ k)‖ ≤ G / m := by
      exact (le_div_iff₀ hm).2 (by simpa [mul_comm] using le_trans hkLinear hkGradBound)
    simpa using hDiv
  rcases (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) (G / m)).tendsto_subseq'
      hEventuallyDirectionMem.frequently with
    ⟨dStar, hdStarBall, ψ, hψ, hDirTendsto⟩
  have hφψ : StrictMono (φ ∘ ψ) := hφ.comp hψ
  have hXTendstoSub : Tendsto (A ∘ (φ ∘ ψ)) atTop (nhds xStar) := by
    simpa [Function.comp_assoc] using hTendsto.comp hψ.tendsto_atTop
  have hDirTendstoSub :
      Tendsto (A.d ∘ (φ ∘ ψ)) atTop (nhds dStar) := by
    change Tendsto (((fun n_1 ↦ A.d (φ n_1)) ∘ ψ)) atTop (nhds dStar)
    exact hDirTendsto
  -- The localized Chapter 2 exact-line-search accumulation theorem identifies the subsequential
  -- limit with a stationary point once the Newton equation is passed to the limit.
  have hAccumulationConditions :
      inner ℝ (∇ f xStar) dStar = 0 ∧
        0 ≤ inner ℝ dStar ((fderiv ℝ (∇ f) xStar) dStar) := by
    refine exactLineSearch_accumulationDirection_firstAndSecondOrderConditions
      f A A.d A.α hD_open hC2 hIterateMemD ?_ ?_ hGradientDirection_nonpos hφψ hxStar
      hXTendstoSub hDirTendstoSub
    · intro k
      exact A.exactLineSearch k (lt_of_not_ge (by simpa [A.terminatedAt_iff] using hNoTerminate k))
    · intro k
      exact A.update k (lt_of_not_ge (by simpa [A.terminatedAt_iff] using hNoTerminate k))
  have hFDerivApplyTendsto :
      Tendsto
        (fun k ↦ (fderiv ℝ (∇ f) (A ((φ ∘ ψ) k))) (A.d ((φ ∘ ψ) k)))
        atTop
        (nhds ((fderiv ℝ (∇ f) xStar) dStar)) := by
    have hFDerivTendsto :
        Tendsto (fun k ↦ fderiv ℝ (∇ f) (A ((φ ∘ ψ) k))) atTop
          (nhds (fderiv ℝ (∇ f) xStar)) := by
      have hFDerivAt :
          ContinuousAt (fderiv ℝ (∇ f)) xStar :=
        continuousAt_gradientFDeriv_of_contDiffOn f hD_open hC2 hxStar
      have hFDerivAtTendsto :
          Tendsto (fderiv ℝ (∇ f)) (nhds xStar) (nhds (fderiv ℝ (∇ f) xStar)) :=
        hFDerivAt.tendsto
      exact hFDerivAtTendsto.comp hXTendstoSub
    have hApplyCont :
        Continuous
          (fun p :
              (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) ×
                EuclideanSpace ℝ (Fin n) ↦ p.1 p.2) := by
      continuity
    have hPair :
        Tendsto
          (fun k ↦
            (fderiv ℝ (∇ f) (A ((φ ∘ ψ) k)), A.d ((φ ∘ ψ) k)))
          atTop
          (nhds (fderiv ℝ (∇ f) xStar, dStar)) := by
      have hFDerivTendsto' :
          Tendsto (fun k ↦ fderiv ℝ (∇ f) (A ((φ ∘ ψ) k))) atTop
            (nhds (fderiv ℝ (∇ f) xStar)) := hFDerivTendsto
      simpa [nhds_prod_eq, Function.comp] using hFDerivTendsto'.prodMk hDirTendstoSub
    have hApplyTendsto :
        Tendsto
          (fun p :
            (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) ×
              EuclideanSpace ℝ (Fin n) ↦ p.1 p.2)
          (nhds (fderiv ℝ (∇ f) xStar, dStar))
          (nhds ((fderiv ℝ (∇ f) xStar) dStar)) :=
      hApplyCont.continuousAt.tendsto
    exact hApplyTendsto.comp hPair
  have hGradAtStarTendsto :
      Tendsto (fun k ↦ ∇ f (A ((φ ∘ ψ) k))) atTop (nhds (∇ f xStar)) := by
    have hGradAt :
        ContinuousAt (∇ f) xStar :=
      continuousAt_gradient_of_contDiffOn f hD_open hC1 hxStar
    have hGradAtTendsto :
        Tendsto (∇ f) (nhds xStar) (nhds (∇ f xStar)) :=
      hGradAt.tendsto
    exact hGradAtTendsto.comp hXTendstoSub
  have hNewtonEventually :
      (fun k ↦ (fderiv ℝ (∇ f) (A ((φ ∘ ψ) k))) (A.d ((φ ∘ ψ) k))) =ᶠ[atTop]
        fun k ↦ -∇ f (A ((φ ∘ ψ) k)) := by
    refine Filter.Eventually.of_forall fun k ↦ ?_
    have hkActive : A.ε < ‖A.g ((φ ∘ ψ) k)‖ :=
      lt_of_not_ge (by simpa [A.terminatedAt_iff] using hNoTerminate ((φ ∘ ψ) k))
    have hNewtonEq :
        (fderiv ℝ (∇ f) (A ((φ ∘ ψ) k))) (A.d ((φ ∘ ψ) k)) =
          -A.g ((φ ∘ ψ) k) := by
      rw [(A.hessian ((φ ∘ ψ) k) hkActive).fderiv, A.linearSystem ((φ ∘ ψ) k) hkActive]
    calc
      (fderiv ℝ (∇ f) (A ((φ ∘ ψ) k))) (A.d ((φ ∘ ψ) k)) = -A.g ((φ ∘ ψ) k) := hNewtonEq
      _ = -∇ f (A ((φ ∘ ψ) k)) := by rw [← A.gradient_eq ((φ ∘ ψ) k)]
  have hNewtonLimit :
      (fderiv ℝ (∇ f) xStar) dStar = -∇ f xStar := by
    exact tendsto_nhds_unique hFDerivApplyTendsto
      ((tendsto_congr' hNewtonEventually).2 hGradAtStarTendsto.neg)
  have hxStarC2 : ContDiffAt ℝ 2 f xStar := hC2.contDiffAt (hD_open.mem_nhds hxStar)
  have hLowerAtStar :
      m * ‖dStar‖ ^ (2 : ℕ) ≤ inner ℝ dStar ((fderiv ℝ (∇ f) xStar) dStar) := by
    have hLowerRaw : m * ‖dStar‖ ^ (2 : ℕ) ≤ (iteratedFDeriv ℝ 2 f xStar) ![dStar, dStar] :=
      hLower xStar hxStarLevelD dStar
    have hDiag :
        (iteratedFDeriv ℝ 2 f xStar) ![dStar, dStar] = hessianQuadraticAt f xStar dStar := by
      symm
      exact hessianQuadraticAt_eq_iteratedFDeriv_diag_of_contDiffAt hxStarC2
    rw [hDiag, hessianQuadraticAt, hessianAt] at hLowerRaw
    exact hLowerRaw
  have hOrth' : inner ℝ dStar (∇ f xStar) = 0 := by
    simpa [real_inner_comm] using hAccumulationConditions.1
  have hCurvatureZero : inner ℝ dStar ((fderiv ℝ (∇ f) xStar) dStar) = 0 := by
    rw [hNewtonLimit, inner_neg_right, hOrth', neg_zero]
  have hdStarZero : dStar = 0 := by
    have hNormSqZero : ‖dStar‖ ^ (2 : ℕ) = 0 := by
      nlinarith [hLowerAtStar, hAccumulationConditions.2, hm, hCurvatureZero]
    have hNormZero : ‖dStar‖ = 0 := by
      nlinarith [hNormSqZero, norm_nonneg dStar]
    exact norm_eq_zero.mp hNormZero
  have hGradZero : ∇ f xStar = 0 := by
    have hZeroApply : (fderiv ℝ (∇ f) xStar) dStar = 0 := by simp [hdStarZero]
    rw [hNewtonLimit] at hZeroApply
    exact neg_eq_zero.mp hZeroApply
  -- Finally upgrade stationarity to minimization using convexity of the objective on `D`.
  have hStrict : StrictConvexOn ℝ D f :=
    strictConvexOnDomain_of_theoremWideLowerLevelHessian
      hD_open hD_convex hC2 hLevelHessian
  have hConv : ConvexOn ℝ D f := hStrict.convexOn
  have hDiffOn : DifferentiableOn ℝ f D := hC1.differentiableOn one_ne_zero
  intro y hy
  have hSupport :
      f xStar + inner ℝ (∇ f xStar) (y - xStar) ≤ f y :=
    ge_gradient_inner_sub_of_convexOn hD_open hConv hDiffOn hxStar hy
  simpa [hGradZero] using hSupport

/-- Companion accumulation-point consequence of Chapter03 Theorem 3.2.4 (2): under zero stopping
tolerance, the theorem-wide start-point assumption `A.x0 ∈ D`, the source lower-level Hessian
hypothesis, and the minimal hidden side condition `L(A.x0) ⊆ D`, every accumulation point of a
genuinely nonterminating damped Newton run is a minimizer of `f` on `D`. The labeled
source-facing theorem below keeps the stronger full-sequence convergence-to-unique-minimizer
surface from the book; this theorem is retained only as downstream bridge API. -/
theorem dampedNewton_accumulationPoint_isMinOn
    (hx0 : A.x0 ∈ D)
    (hD_open : IsOpen D)
    (hD_convex : Convex ℝ D)
    (hC2 : ContDiffOn ℝ 2 f D)
    (hLevelHessian : ∀ x0 ∈ D, ∃ m > 0, HasLowerLevelHessianLowerBound D f x0 m)
    (hLevelSubset : lowerLevelSetOn Set.univ f A.x0 ⊆ D)
    (hε : A.ε = 0)
    (hNoTerminate : A.DoesNotTerminate)
    {xStar : EuclideanSpace ℝ (Fin n)} {φ : ℕ → ℕ}
    (hxStar : xStar ∈ D)
    (hφ : StrictMono φ)
    (hTendsto : Tendsto (A ∘ φ) atTop (nhds xStar)) :
    IsMinOn f D xStar := by
  let _ := hε
  rcases hLevelHessian A.x0 hx0 with ⟨m, hm, hLower⟩
  have hC1 : ContDiffOn ℝ 1 f D := by
    simpa using (hC2.of_le (by norm_num) : ContDiffOn ℝ 1 f D)
  have hxStarLe : f xStar ≤ f A.x0 := by
    have hValueTendsto :
        Tendsto (fun k ↦ f (A (φ k))) atTop (nhds (f xStar)) := by
      -- Pass the subsequence limit through continuity of the objective at `xStar`.
      exact ((hC1.contDiffAt (hD_open.mem_nhds hxStar)).continuousAt.tendsto).comp hTendsto
    exact isClosed_Iic.mem_of_tendsto hValueTendsto
      (Filter.Eventually.of_forall fun k ↦
        A.objective_le_initial_of_doesNotTerminate hNoTerminate (φ k))
  have hxStarLevel : xStar ∈ lowerLevelSetOn Set.univ f A.x0 := by
    exact (mem_lowerLevelSetOn Set.univ f A.x0 xStar).2 ⟨by simp, hxStarLe⟩
  have hxStarLevelD : xStar ∈ lowerLevelSetOn D f A.x0 := by
    exact (mem_lowerLevelSetOn D f A.x0 xStar).2 ⟨hxStar, hxStarLe⟩
  have hIterateLevel : ∀ k : ℕ, A k ∈ lowerLevelSetOn Set.univ f A.x0 := by
    intro k
    exact ⟨by simp, A.objective_le_initial_of_doesNotTerminate hNoTerminate k⟩
  have hIterateMemD : ∀ k : ℕ, A k ∈ D := by
    intro k
    exact hLevelSubset (hIterateLevel k)
  have hGradientDirection_nonpos :
      ∀ k : ℕ, inner ℝ (∇ f (A k)) (A.d k) ≤ 0 := by
    intro k
    have hkActive : A.ε < ‖A.g k‖ := by
      exact lt_of_not_ge (by simpa [A.terminatedAt_iff] using hNoTerminate k)
    have hkLevel : A k ∈ lowerLevelSetOn Set.univ f A.x0 := hIterateLevel k
    have hkD : A k ∈ D := hLevelSubset hkLevel
    have hkLevelD : A k ∈ lowerLevelSetOn D f A.x0 := by
      exact (mem_lowerLevelSetOn D f A.x0 (A k)).2 ⟨hkD, hkLevel.2⟩
    have hkC2 : ContDiffAt ℝ 2 f (A k) := hC2.contDiffAt (hD_open.mem_nhds hkD)
    have hCurvature :
        m * ‖A.d k‖ ^ (2 : ℕ) ≤ -inner ℝ (A.d k) (A.g k) := by
      have hLowerAt :
          m * ‖A.d k‖ ^ (2 : ℕ) ≤
            (iteratedFDeriv ℝ 2 f (A k)) ![A.d k, A.d k] :=
        hLower (A k) hkLevelD (A.d k)
      have hDiag :
          (iteratedFDeriv ℝ 2 f (A k)) ![A.d k, A.d k] =
            hessianQuadraticAt f (A k) (A.d k) := by
        symm
        exact hessianQuadraticAt_eq_iteratedFDeriv_diag_of_contDiffAt hkC2
      rw [hDiag, hessianQuadraticAt, hessianAt, (A.hessian k hkActive).fderiv,
        A.linearSystem k hkActive] at hLowerAt
      simpa using hLowerAt
    have hNonneg : 0 ≤ m * ‖A.d k‖ ^ (2 : ℕ) := by positivity
    have hInnerNonpos : inner ℝ (A.d k) (A.g k) ≤ 0 := by
      linarith
    simpa [real_inner_comm, A.gradient_eq k] using hInnerNonpos
  rcases subseqDirectionEventuallyMemClosedBall_of_tendsto
      A hx0 hD_open hC2 hLevelHessian hLevelSubset hNoTerminate hxStar hTendsto with
    ⟨R, hR, hEventuallyDirectionMem⟩
  rcases (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) R).tendsto_subseq'
      hEventuallyDirectionMem.frequently with
    ⟨dStar, _, ψ, hψ, hDirTendsto⟩
  have hφψ : StrictMono (φ ∘ ψ) := hφ.comp hψ
  have hXTendstoSub : Tendsto (A ∘ (φ ∘ ψ)) atTop (nhds xStar) := by
    simpa [Function.comp_assoc] using hTendsto.comp hψ.tendsto_atTop
  have hDirTendstoSub :
      Tendsto (A.d ∘ (φ ∘ ψ)) atTop (nhds dStar) := by
    change Tendsto (((fun n_1 ↦ A.d (φ n_1)) ∘ ψ)) atTop (nhds dStar)
    exact hDirTendsto
  -- Pass the exact-line-search Newton equation to the subsequential limit.
  have hAccumulationConditions :
      inner ℝ (∇ f xStar) dStar = 0 ∧
        0 ≤ inner ℝ dStar ((fderiv ℝ (∇ f) xStar) dStar) := by
    refine exactLineSearch_accumulationDirection_firstAndSecondOrderConditions
      f A A.d A.α hD_open hC2 hIterateMemD ?_ ?_ hGradientDirection_nonpos hφψ hxStar
      hXTendstoSub hDirTendstoSub
    · intro k
      exact A.exactLineSearch k (lt_of_not_ge (by simpa [A.terminatedAt_iff] using hNoTerminate k))
    · intro k
      exact A.update k (lt_of_not_ge (by simpa [A.terminatedAt_iff] using hNoTerminate k))
  have hFDerivApplyTendsto :
      Tendsto
        (fun k ↦ (fderiv ℝ (∇ f) (A ((φ ∘ ψ) k))) (A.d ((φ ∘ ψ) k)))
        atTop
        (nhds ((fderiv ℝ (∇ f) xStar) dStar)) := by
    have hFDerivTendsto :
        Tendsto (fun k ↦ fderiv ℝ (∇ f) (A ((φ ∘ ψ) k))) atTop
          (nhds (fderiv ℝ (∇ f) xStar)) := by
      have hFDerivAt :
          ContinuousAt (fderiv ℝ (∇ f)) xStar :=
        continuousAt_gradientFDeriv_of_contDiffOn f hD_open hC2 hxStar
      exact hFDerivAt.tendsto.comp hXTendstoSub
    have hApplyCont :
        Continuous
          (fun p :
              (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) ×
                EuclideanSpace ℝ (Fin n) ↦ p.1 p.2) := by
      continuity
    have hPair :
        Tendsto
          (fun k ↦
            (fderiv ℝ (∇ f) (A ((φ ∘ ψ) k)), A.d ((φ ∘ ψ) k)))
          atTop
          (nhds (fderiv ℝ (∇ f) xStar, dStar)) := by
      simpa [nhds_prod_eq, Function.comp] using hFDerivTendsto.prodMk hDirTendstoSub
    have hApplyTendsto :
        Tendsto
          (fun p :
            (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) ×
              EuclideanSpace ℝ (Fin n) ↦ p.1 p.2)
          (nhds (fderiv ℝ (∇ f) xStar, dStar))
          (nhds ((fderiv ℝ (∇ f) xStar) dStar)) :=
      hApplyCont.continuousAt.tendsto
    exact hApplyTendsto.comp hPair
  have hGradAtStarTendsto :
      Tendsto (fun k ↦ ∇ f (A ((φ ∘ ψ) k))) atTop (nhds (∇ f xStar)) := by
    exact
      ((continuousAt_gradient_of_contDiffOn f hD_open hC1 hxStar).tendsto).comp hXTendstoSub
  have hNewtonEventually :
      (fun k ↦ (fderiv ℝ (∇ f) (A ((φ ∘ ψ) k))) (A.d ((φ ∘ ψ) k))) =ᶠ[atTop]
        fun k ↦ -∇ f (A ((φ ∘ ψ) k)) := by
    refine Filter.Eventually.of_forall fun k ↦ ?_
    have hkActive : A.ε < ‖A.g ((φ ∘ ψ) k)‖ :=
      lt_of_not_ge (by simpa [A.terminatedAt_iff] using hNoTerminate ((φ ∘ ψ) k))
    have hNewtonEq :
        (fderiv ℝ (∇ f) (A ((φ ∘ ψ) k))) (A.d ((φ ∘ ψ) k)) =
          -A.g ((φ ∘ ψ) k) := by
      rw [(A.hessian ((φ ∘ ψ) k) hkActive).fderiv, A.linearSystem ((φ ∘ ψ) k) hkActive]
    calc
      (fderiv ℝ (∇ f) (A ((φ ∘ ψ) k))) (A.d ((φ ∘ ψ) k)) = -A.g ((φ ∘ ψ) k) := hNewtonEq
      _ = -∇ f (A ((φ ∘ ψ) k)) := by rw [← A.gradient_eq ((φ ∘ ψ) k)]
  have hNewtonLimit :
      (fderiv ℝ (∇ f) xStar) dStar = -∇ f xStar := by
    exact tendsto_nhds_unique hFDerivApplyTendsto
      ((tendsto_congr' hNewtonEventually).2 hGradAtStarTendsto.neg)
  have hxStarC2 : ContDiffAt ℝ 2 f xStar := hC2.contDiffAt (hD_open.mem_nhds hxStar)
  have hLowerAtStar :
      m * ‖dStar‖ ^ (2 : ℕ) ≤ inner ℝ dStar ((fderiv ℝ (∇ f) xStar) dStar) := by
    have hLowerRaw : m * ‖dStar‖ ^ (2 : ℕ) ≤ (iteratedFDeriv ℝ 2 f xStar) ![dStar, dStar] :=
      hLower xStar hxStarLevelD dStar
    have hDiag :
        (iteratedFDeriv ℝ 2 f xStar) ![dStar, dStar] = hessianQuadraticAt f xStar dStar := by
      symm
      exact hessianQuadraticAt_eq_iteratedFDeriv_diag_of_contDiffAt hxStarC2
    rw [hDiag, hessianQuadraticAt, hessianAt] at hLowerRaw
    exact hLowerRaw
  have hOrth' : inner ℝ dStar (∇ f xStar) = 0 := by
    simpa [real_inner_comm] using hAccumulationConditions.1
  have hCurvatureZero : inner ℝ dStar ((fderiv ℝ (∇ f) xStar) dStar) = 0 := by
    rw [hNewtonLimit, inner_neg_right, hOrth', neg_zero]
  have hdStarZero : dStar = 0 := by
    have hNormSqZero : ‖dStar‖ ^ (2 : ℕ) = 0 := by
      nlinarith [hLowerAtStar, hAccumulationConditions.2, hm, hCurvatureZero]
    have hNormZero : ‖dStar‖ = 0 := by
      nlinarith [hNormSqZero, norm_nonneg dStar]
    exact norm_eq_zero.mp hNormZero
  have hGradZero : ∇ f xStar = 0 := by
    have hZeroApply : (fderiv ℝ (∇ f) xStar) dStar = 0 := by simp [hdStarZero]
    rw [hNewtonLimit] at hZeroApply
    exact neg_eq_zero.mp hZeroApply
  -- A zero gradient on the strictly convex domain makes `xStar` the minimizer on `D`.
  have hStrict : StrictConvexOn ℝ D f :=
    strictConvexOnDomain_of_theoremWideLowerLevelHessian
      hD_open hD_convex hC2 hLevelHessian
  have hConv : ConvexOn ℝ D f := hStrict.convexOn
  have hDiffOn : DifferentiableOn ℝ f D := hC1.differentiableOn one_ne_zero
  intro y hy
  have hSupport :
      f xStar + inner ℝ (∇ f xStar) (y - xStar) ≤ f y :=
    ge_gradient_inner_sub_of_convexOn hD_open hConv hDiffOn hxStar hy
  simpa [hGradZero] using hSupport

/-- Companion bridge for Chapter03 Theorem 3.2.4 (2): if `xStar` minimizes `f` on `D`, lies in
the anchored full lower level set `L(A.x0) = lowerLevelSetOn Set.univ f A.x0`, and that lower
level set is contained in `D`, then `xStar` is already a global minimizer of `f`. This keeps the
source-facing whole-space minimizer conclusion available once the labeled theorem's explicit
level-set side conditions have produced minimization on `D`. -/
private theorem dampedNewton_isMinOn_univ_of_isMinOn_domain
    {xStar : EuclideanSpace ℝ (Fin n)}
    (hxStar : xStar ∈ D)
    (hxStarLevel : xStar ∈ lowerLevelSetOn Set.univ f A.x0)
    (hLevelSubset : lowerLevelSetOn Set.univ f A.x0 ⊆ D)
    (hMinD : IsMinOn f D xStar) :
    IsMinOn f Set.univ xStar := by
  let _ := hxStar
  intro y hy
  by_cases hyLevel : y ∈ lowerLevelSetOn Set.univ f A.x0
  · -- Inside the anchored lower level set, the explicit subset hypothesis moves the point back
    -- into the domain where the known minimizer property applies.
    exact hMinD (hLevelSubset hyLevel)
  · -- Outside that level set, the point already has strictly larger objective value than `A.x0`,
    -- while `xStar` lies below the same anchor level.
    have hxStarLe : f xStar ≤ f A.x0 :=
      (mem_lowerLevelSetOn Set.univ f A.x0 xStar).1 hxStarLevel |>.2
    have hy_not_le : ¬ f y ≤ f A.x0 := by
      intro hyLe
      exact hyLevel <| (mem_lowerLevelSetOn Set.univ f A.x0 y).2 ⟨by simp, hyLe⟩
    have hanchor_lt : f A.x0 < f y := lt_of_not_ge hy_not_le
    exact le_trans hxStarLe hanchor_lt.le

/-- Chapter03 Theorem 3.2.4. If the run of Algorithm 3.2.3 generated from `A.x0` never
satisfies its stop test, the stopping tolerance is zero, the initial point `A.x0` lies in the
open convex domain `D`, the Hessian of `f` has a uniform positive lower bound on each domain
lower level set `lowerLevelSetOn D f x0 = {x ∈ D | f x ≤ f x0}` as in the source theorem-wide
 hypothesis, and the closure of the anchored full level set
 `L(A.x0) = lowerLevelSetOn Set.univ f A.x0` is contained in `D`,
then the whole Newton sequence converges to the unique minimizer of `f`. -/
theorem dampedNewton_infiniteRun_tendsto_uniqueMinimizer
    (hx0 : A.x0 ∈ D)
    (hD_open : IsOpen D)
    (hD_convex : Convex ℝ D)
    (hC2 : ContDiffOn ℝ 2 f D)
    (hLevelHessian : ∀ x0 ∈ D, ∃ m > 0, HasLowerLevelHessianLowerBound D f x0 m)
    (hε : A.ε = 0)
    (hNoTerminate : A.DoesNotTerminate)
    (hLevelClosureSubset : closure (lowerLevelSetOn Set.univ f A.x0) ⊆ D)
    :
    ∃ xStar : EuclideanSpace ℝ (Fin n),
      Tendsto A atTop (nhds xStar) ∧
        xStar ∈ D ∧
        ∀ y, IsMinOn f Set.univ y ↔ y = xStar := by
  -- Route correction: work on the compact closure of the ambient lower level set, then move
  -- cluster points into `D` through `hLevelClosureSubset`.
  have hLevelSubset : lowerLevelSetOn Set.univ f A.x0 ⊆ D :=
    Set.Subset.trans subset_closure hLevelClosureSubset
  -- The theorem-wide Hessian control makes the anchored level set convex and bounded, hence its
  -- closure is compact.
  have hLevelConvex : Convex ℝ (lowerLevelSetOn Set.univ f A.x0) :=
    initialLowerLevelSet_convex_of_theoremWideLowerLevelHessian
      A.x0 hD_open hD_convex hC2 hLevelHessian hLevelSubset
  have hLevelBounded : Bornology.IsBounded (lowerLevelSetOn Set.univ f A.x0) :=
    initialLowerLevelSet_bounded_of_anchorLowerHessian
      A.x0 hx0 hD_open hD_convex hC2 hLevelHessian hLevelSubset hLevelConvex
  have hLevelCompact : IsCompact (closure (lowerLevelSetOn Set.univ f A.x0)) :=
    hLevelBounded.isCompact_closure
  have hIterateLevel : ∀ k : ℕ, A k ∈ lowerLevelSetOn Set.univ f A.x0 := by
    intro k
    exact ⟨by simp, A.objective_le_initial_of_doesNotTerminate hNoTerminate k⟩
  have hIterateClosure : ∀ k : ℕ, A k ∈ closure (lowerLevelSetOn Set.univ f A.x0) := by
    intro k
    exact subset_closure (hIterateLevel k)
  -- Extract one convergent subsequence in the compact closure and upgrade its limit to a domain
  -- minimizer.
  rcases hLevelCompact.tendsto_subseq hIterateClosure with
    ⟨xStar, hxStarClosure, φ, hφ, hφTendsto⟩
  have hxStar : xStar ∈ D := hLevelClosureSubset hxStarClosure
  have hMinStarD : IsMinOn f D xStar :=
    dampedNewton_accumulationPoint_isMinOn
      A hx0 hD_open hD_convex hC2 hLevelHessian hLevelSubset hε hNoTerminate
      hxStar hφ hφTendsto
  have hStrict : StrictConvexOn ℝ D f :=
    strictConvexOnDomain_of_theoremWideLowerLevelHessian
      hD_open hD_convex hC2 hLevelHessian
  have hxStarLevel : xStar ∈ lowerLevelSetOn Set.univ f A.x0 := by
    -- The extracted domain minimizer already sits below the anchor level.
    refine (mem_lowerLevelSetOn Set.univ f A.x0 xStar).2 ?_
    refine ⟨by simp, ?_⟩
    simpa using hMinStarD hx0
  have hClusterEq :
      ∀ {y : EuclideanSpace ℝ (Fin n)} {ψ : ℕ → ℕ},
        StrictMono ψ → Tendsto (A ∘ ψ) atTop (nhds y) → y = xStar := by
    intro y ψ hψ hψTendsto
    -- Every cluster point lies in the same compact closure, hence back in `D`, where the
    -- accumulation-point theorem makes it another minimizer.
    have hyClosure : y ∈ closure (lowerLevelSetOn Set.univ f A.x0) := by
      exact isClosed_closure.mem_of_tendsto hψTendsto <|
        Filter.Eventually.of_forall fun k ↦ hIterateClosure (ψ k)
    have hyD : y ∈ D := hLevelClosureSubset hyClosure
    have hMinYD : IsMinOn f D y :=
      dampedNewton_accumulationPoint_isMinOn
        A hx0 hD_open hD_convex hC2 hLevelHessian hLevelSubset hε hNoTerminate
        hyD hψ hψTendsto
    exact hStrict.eq_of_isMinOn hMinYD hMinStarD hyD hxStar
  have hTendstoA : Tendsto A atTop (nhds xStar) := by
    refine Metric.tendsto_atTop.2 ?_
    intro ε hεpos
    -- A subsequence staying outside the `ε`-ball would have a cluster point in the compact bad
    -- set, contradicting uniqueness of cluster points.
    by_contra hNotEventually
    have hNotNear :
        ¬ ∀ᶠ k in atTop, dist (A k) xStar < ε := by
      intro hEventuallyNear
      rcases Filter.eventually_atTop.1 hEventuallyNear with ⟨N, hN⟩
      exact hNotEventually ⟨N, hN⟩
    have hFrequentlyFar :
        ∃ᶠ k in atTop, ¬ dist (A k) xStar < ε :=
      Filter.not_eventually.1 hNotNear
    have hFrequentlyBad :
        ∃ᶠ k in atTop,
          A k ∈ closure (lowerLevelSetOn Set.univ f A.x0) ∩ (Metric.ball xStar ε)ᶜ := by
      refine (hFrequentlyFar.and_eventually (Filter.Eventually.of_forall hIterateClosure)).mono ?_
      intro k hk
      refine ⟨hk.2, ?_⟩
      simpa [Metric.mem_ball] using hk.1
    have hBadClosed :
        IsClosed (closure (lowerLevelSetOn Set.univ f A.x0) ∩ (Metric.ball xStar ε)ᶜ) :=
      isClosed_closure.inter Metric.isOpen_ball.isClosed_compl
    have hBadCompact :
        IsCompact (closure (lowerLevelSetOn Set.univ f A.x0) ∩ (Metric.ball xStar ε)ᶜ) :=
      hLevelCompact.of_isClosed_subset hBadClosed Set.inter_subset_left
    rcases hBadCompact.tendsto_subseq' hFrequentlyBad with
      ⟨y, hyBad, ψ, hψ, hψTendsto⟩
    have hyEq : y = xStar := hClusterEq hψ hψTendsto
    have hyBall : y ∈ Metric.ball xStar ε := by
      simpa [Metric.mem_ball, hyEq] using hεpos
    exact hyBad.2 hyBall
  refine ⟨xStar, hTendstoA, hxStar, ?_⟩
  intro y
  constructor
  · intro hyMin
    -- Strict convexity on `D` makes the extracted minimizer the only global minimizer.
    exact globalMinimizer_eq_of_domainMinimizer
      A hLevelSubset hStrict hxStar hMinStarD hyMin
  · intro hyEq
    -- Once the extracted point is known to minimize on `D`, the anchored level-set control
    -- upgrades it to a global minimizer.
    subst hyEq
    exact
      dampedNewton_isMinOn_univ_of_isMinOn_domain
        A hxStar hxStarLevel hLevelSubset hMinStarD

end Theorem324Convergence

end
