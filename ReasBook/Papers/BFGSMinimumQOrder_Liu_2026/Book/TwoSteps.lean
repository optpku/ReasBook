/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yin Liu
-/

import Book.Sextic
import ReasLib.Optimization.BFGS.BranchFixedPoint
import ReasLib.Optimization.BFGS.UniformBranch

open Filter Topology QConvergence
open scoped EuclideanSpace
noncomputable section
namespace BFGS.Sextic

/-- Relative error at the scale of one even iterate. -/
structure Estimate (C r y u : ℝ) : Prop where
  lower : u / 2 ≤ y
  upper : y ≤ 2 * u
  cubic : |y - u| ≤ C * r ^ 3 * u

def oddDir (a z : ℝ) : Space 2 := !₂[z * a ^ 3, 1]

/-- A local, two-step condition only. The last direction does not depend on
the magnitude of the next odd gradient. -/
structure Link (C a t z a' t' z' : ℝ) (p q r : Space 2) : Prop where
  gx : gradient sextic p 0 = a
  gy : gradient sextic p 1 = t * a ^ 3
  odd : ∃ b : ℝ, b ≠ 0 ∧ gradient sextic q = b • oddDir a z
  next_grad : gradient sextic r = !₂[a', t' * a' ^ 3]
  comp1 : inner ℝ (gradient sextic q) (q - p) = 0
  comp2 : inner ℝ (gradient sextic r) (r - q) = 0
  chord1 : gradient sextic r ∈ Submodule.span ℝ {gradient sextic q - gradient sextic p}
  chord2 : oddDir a' z' ∈ Submodule.span ℝ {gradient sextic r - gradient sextic q}
  size : 3 / 4 * |a| ≤ ‖p‖ ∧ ‖p‖ ≤ 2 * |a|
  err1 : Estimate C ‖p‖ ‖q‖ (t * ‖p‖ ^ 3)
  err2 : Estimate C ‖p‖ ‖r‖ (‖q‖ * ‖p‖ ^ 3)

/-- Remaining local construction. No infinite sequence, radius schedule or
convergence property is assumed. -/
structure InverseData (ε : ℝ) extends Branches ε where
  C : ℝ
  point : ℝ → ℝ → Space 2
  pair : ∀ (b : Bool) (a t' z' : ℝ), Box ε (a, t', z') →
    ∀ a' t z, f b (a, t', z') = (a', t, z) → a ≠ 0 → 0 < t →
    a' ≠ 0 ∧ ∃ q, Link C a t z a' t' z' (point a t) q (point a' t')

def LocalBranches : Prop :=
  ∀ R : ℝ, 0 < R → ∃ ε, 0 < ε ∧ ε ≤ 1 / 8 ∧ 2 * ε < R ∧ Nonempty (InverseData ε)

end BFGS.Sextic
