/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap02.Definition_2_10
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap01.Definition_1_4_15

noncomputable section

/-- The leading-coordinate subspace `ℝ^{k,n}` of `ℝⁿ`, consisting of vectors whose coordinates
from `k + 1` through `n` vanish in one-based indexing. -/
def Nesterov.coordinateSubspace (k n : ℕ) : Submodule ℝ (EuclideanSpace ℝ (Fin n)) :=
  Submodule.comap (EuclideanSpace.equiv (Fin n) ℝ).toLinearEquiv.toLinearMap
    (Submodule.pi Set.univ (fun i : Fin n ↦ if i.1 < k then ⊤ else ⊥))

scoped[CoordinateSubspace] notation "ℝ^{" k "," n "}" => Nesterov.coordinateSubspace k n
open scoped CoordinateSubspace

/-- Membership in `ℝ^{k,n}` is equivalent to vanishing of all coordinates with
index at least `k` in zero-based indexing. -/
-- Proof sketch: unfold `Nesterov.coordinateSubspace` and `Submodule.mem_pi`; for each coordinate,
-- membership in `⊤` is automatic and membership in `⊥` is equivalent to the coordinate being
-- zero.
theorem mem_coordinateSubspace_iff {k n : ℕ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ ℝ^{k,n} ↔ ∀ i : Fin n, k ≤ i.1 → x i = 0 := by
  constructor
  · intro hx i hi
    -- Coordinates landing in the `⊥`-fiber of the defining `Submodule.pi` must vanish.
    simpa [hi, not_lt.mpr hi] using hx i
  · intro hx i
    by_cases hi : i.1 < k
    · -- Coordinates in the active prefix lie in the `⊤`-fiber automatically.
      simp [hi]
    · -- Coordinates in the zero tail are exactly the coordinates constrained to lie in `⊥`.
      have hki : k ≤ i.1 := Nat.le_of_not_lt hi
      simp [hi, hx i hki]
