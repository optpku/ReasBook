/-
Authors: Yifan Bai, Zichen Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@4885723414c12d37f87f501b8d8b3115b62742f8:README.md (formalization Contributors column).
-/

import Mathlib
import Incoming.ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap03.Theorem_3_16_1
import Incoming.ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap06.Definition_6_22
import ReasLib.Analysis.Convex.OrthantDuality
import ReasLib.Analysis.Convex.ConeProjection
import ReasLib.Analysis.InnerProductSpace.L2OrthantProjection

universe u

#check (_root_.lp.nonnegativeOrthant :
  (I : Type u) → Set (lp (fun _ : I ↦ ℝ) 2))

#check (_root_.lp.memℓp_max_zero :
  ∀ {I : Type u} (x : lp (fun _ : I ↦ ℝ) 2), Memℓp (fun i ↦ max (x i) 0) 2)

#check (_root_.lp.posPart :
  ∀ {I : Type u}, lp (fun _ : I ↦ ℝ) 2 → lp (fun _ : I ↦ ℝ) 2)

#check (_root_.lp.posPart_apply :
  ∀ {I : Type u} (x : lp (fun _ : I ↦ ℝ) 2) (i : I), lp.posPart x i = max (x i) 0)

#check (_root_.lp.nonnegativeOrthant_nonempty :
  ∀ {I : Type u}, Set.Nonempty (lp.nonnegativeOrthant I))

#check (_root_.lp.isClosed_nonnegativeOrthant :
  ∀ {I : Type u}, IsClosed (lp.nonnegativeOrthant I))

#check (@_root_.lp.convex_nonnegativeOrthant :
  ∀ {I : Type u}, Convex ℝ (lp.nonnegativeOrthant I))

-- Proof sketch: apply Proposition 6.28 to the closed convex cone `K`. By Example 6.25, the dual
-- cone of `K` is `K` itself, so the residual `x - P x` lies in the negative orthant while `P x`
-- lies in the positive orthant. These complementary sign conditions and the orthogonality relation
-- force each coordinate of `P x` to equal `max (x i) 0`.
/- ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017:Chap06/Example_6_29.lean
Example 6.29: the metric projection onto the coordinatewise nonnegative cone in `ℓ²(I, ℝ)` is
the coordinatewise positive part.
-/
#check (_root_.lp.projectionPoint_nonnegativeOrthant_eq_posPart :
  ∀ {I : Type u} (x : lp (fun _ : I ↦ ℝ) 2),
    projectionPoint (lp.nonnegativeOrthant I)
      (isChebyshev_of_nonempty_isClosed_convex
        lp.nonnegativeOrthant_nonempty
        lp.isClosed_nonnegativeOrthant
        lp.convex_nonnegativeOrthant) x = lp.posPart x)
