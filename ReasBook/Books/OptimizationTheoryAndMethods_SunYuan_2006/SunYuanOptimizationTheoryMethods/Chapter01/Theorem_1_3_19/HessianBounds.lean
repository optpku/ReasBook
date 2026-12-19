/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
Reusable lower-level-set and Hessian-bound primitives for Chapter01 Theorem 1.3.19.
-/

universe u

public section

section LowerLevelSet

variable {E : Type u}

/-- The lower level set of `f` on `S` at the value `f x0`. -/
abbrev lowerLevelSetOn (S : Set E) (f : E → ℝ) (x0 : E) : Set E :=
  {y | y ∈ S ∧ f y ≤ f x0}

/-- Membership in `lowerLevelSetOn S f x0` means belonging to `S` and lying below the level
`f x0`. -/
@[simp] theorem mem_lowerLevelSetOn (S : Set E) (f : E → ℝ) (x0 y : E) :
    y ∈ lowerLevelSetOn S f x0 ↔ y ∈ S ∧ f y ≤ f x0 :=
  Iff.rfl

/-- If `x0 ∈ S`, then the base point belongs to its anchored lower level set. -/
theorem self_mem_lowerLevelSetOn (S : Set E) (f : E → ℝ) {x0 : E} (hx0 : x0 ∈ S) :
    x0 ∈ lowerLevelSetOn S f x0 :=
  ⟨hx0, le_rfl⟩

end LowerLevelSet

section HessianBounds

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- `HasHessianLowerBoundOn S f m` records the quadratic-form lower Hessian bound
`m * ‖u‖ ^ 2 ≤ (iteratedFDeriv ℝ 2 f x) ![u, u]` for all `x ∈ S` and `u : E`. -/
def HasHessianLowerBoundOn (S : Set E) (f : E → ℝ) (m : ℝ) : Prop :=
  ∀ x ∈ S, ∀ u : E, m * ‖u‖ ^ (2 : ℕ) ≤ (iteratedFDeriv ℝ 2 f x) ![u, u]

/-- `HasHessianUpperBoundOn S f M` records the quadratic-form upper Hessian bound
`(iteratedFDeriv ℝ 2 f x) ![u, u] ≤ M * ‖u‖ ^ 2` for all `x ∈ S` and `u : E`. -/
def HasHessianUpperBoundOn (S : Set E) (f : E → ℝ) (M : ℝ) : Prop :=
  ∀ x ∈ S, ∀ u : E, (iteratedFDeriv ℝ 2 f x) ![u, u] ≤ M * ‖u‖ ^ (2 : ℕ)

/-- Restricting an ambient Hessian lower bound to a subset preserves the bound. -/
theorem HasHessianLowerBoundOn.mono
    {S T : Set E} {f : E → ℝ} {m : ℝ}
    (h : HasHessianLowerBoundOn S f m) (hTS : T ⊆ S) :
    HasHessianLowerBoundOn T f m :=
  fun x hx u ↦ h x (hTS hx) u

/-- Package the explicit pointwise Hessian lower-bound body into
`HasHessianLowerBoundOn`. -/
theorem HasHessianLowerBoundOn.intro
    {S : Set E} {f : E → ℝ} {m : ℝ}
    (h : ∀ x ∈ S, ∀ u : E, m * ‖u‖ ^ (2 : ℕ) ≤ (iteratedFDeriv ℝ 2 f x) ![u, u]) :
    HasHessianLowerBoundOn S f m := by
  -- The owner predicate is defined by exactly this quantified pointwise body.
  exact h

/-- Restricting an ambient Hessian upper bound to a subset preserves the bound. -/
theorem HasHessianUpperBoundOn.mono
    {S T : Set E} {f : E → ℝ} {M : ℝ}
    (h : HasHessianUpperBoundOn S f M) (hTS : T ⊆ S) :
    HasHessianUpperBoundOn T f M :=
  fun x hx u ↦ h x (hTS hx) u

/-- `HasLowerLevelHessianLowerBound S f x0 m` is the source-facing specialization of
`HasHessianLowerBoundOn` to the anchored lower level set `lowerLevelSetOn S f x0`. -/
abbrev HasLowerLevelHessianLowerBound
    (S : Set E) (f : E → ℝ) (x0 : E) (m : ℝ) : Prop :=
  HasHessianLowerBoundOn (lowerLevelSetOn S f x0) f m

/-- `HasLowerLevelHessianUpperBound S f x0 M` is the source-facing specialization of
`HasHessianUpperBoundOn` to the anchored lower level set `lowerLevelSetOn S f x0`. -/
abbrev HasLowerLevelHessianUpperBound
    (S : Set E) (f : E → ℝ) (x0 : E) (M : ℝ) : Prop :=
  HasHessianUpperBoundOn (lowerLevelSetOn S f x0) f M

end HessianBounds
