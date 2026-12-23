/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter01.Theorem_1_3_19
import SunYuanOptimizationTheoryMethods.Chapter01.Theorem_1_3_14
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Convex.Extrema
import Mathlib.Analysis.Convex.Strong
import Mathlib.Analysis.InnerProductSpace.PiL2

-- Domain sampling for this refine pass:
-- * primary domain: lower level sets and Hessian bounds in Chapter 5 quasi-Newton convergence;
-- * source-facing owner: `HasQuasiNewtonGlobalConvergenceAssumptions`;
-- * core/canonical project owners: `lowerLevelSetOn`, `HasHessianLowerBoundOn`,
--   `HasHessianUpperBoundOn`;
-- * core/canonical mathlib owner: `StrongConvexOn`;
-- * bridge/view layer: `quasiNewtonLevelSet` is the source-facing `L(x0)` surface, realized as
--   the canonical owner `lowerLevelSetOn Set.univ f x0`.
-- Primitive data here is the Chapter 5 assumption package itself: openness, convexity, and
-- regularity on `D`, containment of `L(x0)` in `D`, and ambient lower/upper Hessian bounds on
-- `D`. The lower-level-set bounds, strong convexity, strict convexity, and uniqueness are
-- derived API.

section Chapter05Assumption531

variable {n : ℕ}

local notation "Point" => EuclideanSpace ℝ (Fin n)

/-- The Chapter 5 level set `L(x0) = {x | f x ≤ f x0}`. This is the source-facing bridge to the
canonical lower-level-set owner `lowerLevelSetOn`. -/
abbrev quasiNewtonLevelSet (f : Point → ℝ) (x0 : Point) : Set Point :=
  lowerLevelSetOn Set.univ f x0

@[simp] theorem mem_quasiNewtonLevelSet
    {f : Point → ℝ} {x0 x : Point} :
    x ∈ quasiNewtonLevelSet f x0 ↔ f x ≤ f x0 := by
  simp [quasiNewtonLevelSet]

/-- Source-facing assumption package for Chapter05 Assumption 5.3.1: `f` is twice continuously
differentiable on a convex set `D`, the level set `L(x0) = {x | f x ≤ f x0}` is contained in `D`,
and there are positive constants `m` and `M` giving lower and upper Hessian bounds on all of `D`.
The canonical lower-level-set bounds used later are derived by restriction. -/
class HasQuasiNewtonGlobalConvergenceAssumptions
    (D : Set Point) (f : Point → ℝ) (x0 : Point) : Prop where
  open_domain : IsOpen D
  convex_domain : Convex ℝ D
  contDiffOn : ContDiffOn ℝ 2 f D
  levelSet_subset : quasiNewtonLevelSet f x0 ⊆ D
  lower_hessian :
    ∃ m > 0, HasHessianLowerBoundOn D f m
  upper_hessian :
    ∃ M > 0, HasHessianUpperBoundOn D f M

/-- The base point belongs to its own quasi-Newton level set. -/
theorem mem_quasiNewtonLevelSet_self (f : Point → ℝ) (x0 : Point) :
    x0 ∈ quasiNewtonLevelSet f x0 := by
  simp [quasiNewtonLevelSet]

theorem HasQuasiNewtonGlobalConvergenceAssumptions.x0_mem
    {D : Set Point} {f : Point → ℝ} {x0 : Point}
    (h : HasQuasiNewtonGlobalConvergenceAssumptions D f x0) :
    x0 ∈ D :=
  h.levelSet_subset (mem_quasiNewtonLevelSet_self f x0)

/-- Under Assumption 5.3.1, the source-facing level set `L(x0)` agrees with the canonical
lower-level-set owner on `D`. -/
theorem HasQuasiNewtonGlobalConvergenceAssumptions.levelSet_eq_lowerLevelSetOn
    {D : Set Point} {f : Point → ℝ} {x0 : Point}
    (h : HasQuasiNewtonGlobalConvergenceAssumptions D f x0) :
    quasiNewtonLevelSet f x0 = lowerLevelSetOn D f x0 := by
  ext x
  rw [mem_quasiNewtonLevelSet, mem_lowerLevelSetOn]
  constructor
  · intro hx
    exact ⟨h.levelSet_subset (by simpa using hx), hx⟩
  · intro hx
    exact hx.2

/-- The quasi-Newton global-convergence assumptions imply that the level set `L(x0)` meets the
domain `D`, since the base point `x0` lies in `L(x0)` and `L(x0) ⊆ D`. -/
theorem HasQuasiNewtonGlobalConvergenceAssumptions.levelSetInter_nonempty
    {D : Set Point} {f : Point → ℝ} {x0 : Point}
    (h : HasQuasiNewtonGlobalConvergenceAssumptions D f x0) :
    (quasiNewtonLevelSet f x0 ∩ D : Set Point).Nonempty :=
  ⟨x0, mem_quasiNewtonLevelSet_self f x0, h.x0_mem⟩

/-- The ambient lower Hessian bound from Assumption 5.3.1 restricts to the canonical lower-level
set owner `lowerLevelSetOn D f x0`. -/
theorem HasQuasiNewtonGlobalConvergenceAssumptions.lower_hessianOn_levelSet
    {D : Set Point} {f : Point → ℝ} {x0 : Point}
    (h : HasQuasiNewtonGlobalConvergenceAssumptions D f x0) :
    ∃ m > 0, HasLowerLevelHessianLowerBound D f x0 m := by
  rcases h.lower_hessian with ⟨m, hm, hLower⟩
  refine ⟨m, hm, hLower.mono ?_⟩
  intro x hx
  exact hx.1

/-- The ambient upper Hessian bound from Assumption 5.3.1 restricts to the canonical lower-level
set owner `lowerLevelSetOn D f x0`. -/
theorem HasQuasiNewtonGlobalConvergenceAssumptions.upper_hessianOn_levelSet
    {D : Set Point} {f : Point → ℝ} {x0 : Point}
    (h : HasQuasiNewtonGlobalConvergenceAssumptions D f x0) :
    ∃ M > 0, HasLowerLevelHessianUpperBound D f x0 M := by
  rcases h.upper_hessian with ⟨M, hM, hUpper⟩
  refine ⟨M, hM, hUpper.mono ?_⟩
  intro x hx
  exact hx.1

/-- Assumption 5.3.1 makes the level set `L(x0)` convex by the Chapter 1 lower-level-set owner.
-/
theorem HasQuasiNewtonGlobalConvergenceAssumptions.levelSet_convex
    {D : Set Point} {f : Point → ℝ} {x0 : Point}
    (h : HasQuasiNewtonGlobalConvergenceAssumptions D f x0) :
    Convex ℝ (quasiNewtonLevelSet f x0) := by
  simpa [h.levelSet_eq_lowerLevelSetOn] using
    lowerLevelSetOn.convex_lowerLevelSetOn_of_hessian_uniformly_pos
      D f x0 h.x0_mem h.open_domain h.convex_domain h.contDiffOn h.lower_hessian

/-- The lower Hessian bound in the quasi-Newton global-convergence assumptions makes the
Hessian quadratic form strictly positive in every nonzero direction on `L(x0)`. -/
theorem HasQuasiNewtonGlobalConvergenceAssumptions.hessian_positive_definite_on_levelSet
    {D : Set Point} {f : Point → ℝ} {x0 : Point}
    (h : HasQuasiNewtonGlobalConvergenceAssumptions D f x0) :
    ∀ x ∈ quasiNewtonLevelSet f x0, ∀ u : Point, u ≠ 0 →
      0 < (iteratedFDeriv ℝ 2 f x) ![u, u] := by
  rcases h.lower_hessian with ⟨m, hm, hLower⟩
  intro x hx u hu
  -- Restrict the ambient Hessian lower bound from `D` to the level-set point `x`.
  have hBound :
      m * ‖u‖ ^ (2 : ℕ) ≤ (iteratedFDeriv ℝ 2 f x) ![u, u] :=
    hLower x (h.levelSet_subset hx) u
  -- Positivity of the modulus and the nonzero direction give a strict positive lower bound.
  have hNormSq : 0 < ‖u‖ ^ (2 : ℕ) := by
    have hNorm : 0 < ‖u‖ := norm_pos_iff.mpr hu
    positivity
  have hMul : 0 < m * ‖u‖ ^ (2 : ℕ) := by
    positivity
  exact lt_of_lt_of_le hMul hBound

/-- The lower Hessian bound in Assumption 5.3.1 yields strong convexity on the level set
`L(x0)` for some source constant `m > 0`. -/
theorem HasQuasiNewtonGlobalConvergenceAssumptions.exists_strongConvexOn_levelSet
    {D : Set Point} {f : Point → ℝ} {x0 : Point}
    (h : HasQuasiNewtonGlobalConvergenceAssumptions D f x0) :
    ∃ m > 0, StrongConvexOn (quasiNewtonLevelSet f x0) m f := by
  rcases h.lower_hessian with ⟨m, hm, hLower⟩
  -- Route correction: derive strong convexity on the ambient open convex domain `D` first,
  -- then restrict the shifted convex function to the non-open level set.
  have hStrongD : StrongConvexOn D m f := by
    exact
      (strongConvexOn_iff_iteratedFDeriv_lower_bound
        h.open_domain h.convex_domain h.contDiffOn m).2 hLower
  have hConvexShiftD :
      ConvexOn ℝ D (fun z : Point ↦ f z - (m / 2) * ‖z‖ ^ (2 : ℕ)) := by
    simpa using (strongConvexOn_iff_convex (s := D) (m := m) (f := f)).1 hStrongD
  have hConvexShiftLevel :
      ConvexOn ℝ (quasiNewtonLevelSet f x0)
        (fun z : Point ↦ f z - (m / 2) * ‖z‖ ^ (2 : ℕ)) := by
    exact hConvexShiftD.subset h.levelSet_subset h.levelSet_convex
  refine ⟨m, hm, ?_⟩
  -- Convert the restricted shifted-function convexity back to `StrongConvexOn`.
  exact (strongConvexOn_iff_convex (s := quasiNewtonLevelSet f x0) (m := m) (f := f)).2
    hConvexShiftLevel

/-- Helper for Chapter05 Assumption 5.3.1: a minimizer on `quasiNewtonLevelSet f x0` must itself
lie in that level set, because evaluating the minimizer inequality at the base point gives
`f xStar ≤ f x0`. -/
theorem isMinOn_mem_quasiNewtonLevelSet
    {f : Point → ℝ} {x0 xStar : Point}
    (hxMin : IsMinOn f (quasiNewtonLevelSet f x0) xStar) :
    xStar ∈ quasiNewtonLevelSet f x0 := by
  -- Evaluate the minimizing inequality at the base point `x0`.
  rw [mem_quasiNewtonLevelSet]
  exact (isMinOn_iff.mp hxMin) x0 (mem_quasiNewtonLevelSet_self f x0)

/-- The lower Hessian bound in Assumption 5.3.1 yields the canonical strict-convexity corollary
on the level set `L(x0)`. -/
theorem HasQuasiNewtonGlobalConvergenceAssumptions.strictConvexOn_levelSet
    {D : Set Point} {f : Point → ℝ} {x0 : Point}
    (h : HasQuasiNewtonGlobalConvergenceAssumptions D f x0) :
    StrictConvexOn ℝ (quasiNewtonLevelSet f x0) f := by
  rcases h.exists_strongConvexOn_levelSet with ⟨m, hm, hStrong⟩
  exact hStrong.strictConvexOn hm

/-- The Hessian bounds in the quasi-Newton global-convergence assumptions force any two
minimizers of `f` on `L(x0)` to coincide. -/
theorem HasQuasiNewtonGlobalConvergenceAssumptions.minimizerOnLevelSet_unique
    {D : Set Point} {f : Point → ℝ} {x0 xStar yStar : Point}
    (h : HasQuasiNewtonGlobalConvergenceAssumptions D f x0)
    (hxMin : IsMinOn f (quasiNewtonLevelSet f x0) xStar)
    (hyMin : IsMinOn f (quasiNewtonLevelSet f x0) yStar) :
    xStar = yStar := by
  -- Strict convexity gives uniqueness once both minimizers are known to belong to the level set.
  exact
    h.strictConvexOn_levelSet.eq_of_isMinOn
      hxMin
      hyMin
      (isMinOn_mem_quasiNewtonLevelSet hxMin)
      (isMinOn_mem_quasiNewtonLevelSet hyMin)

/-- Chapter05 Assumption 5.3.1: if `f` attains its minimum on the level set `L(x0)`, then the
Hessian bounds make that minimizer unique. -/
theorem HasQuasiNewtonGlobalConvergenceAssumptions.existsUniqueMinimizerOnLevelSet
    {D : Set Point} {f : Point → ℝ} {x0 : Point}
    (h : HasQuasiNewtonGlobalConvergenceAssumptions D f x0)
    (h_attains : ∃ xStar : Point, IsMinOn f (quasiNewtonLevelSet f x0) xStar) :
    ∃! xStar : Point,
      IsMinOn f (quasiNewtonLevelSet f x0) xStar := by
  rcases h_attains with ⟨xStar, hxStar⟩
  refine ExistsUnique.intro xStar hxStar ?_
  intro yStar hyStar
  -- Reuse the strict-convexity uniqueness lemma for the uniqueness clause.
  exact h.minimizerOnLevelSet_unique hyStar hxStar

end Chapter05Assumption531
