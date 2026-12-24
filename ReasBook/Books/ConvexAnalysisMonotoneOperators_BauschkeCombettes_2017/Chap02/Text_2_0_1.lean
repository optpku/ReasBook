/-
Authors: Yifan Bai, Zichen Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@27b1884b425e21534fa998f6ea571f578671cc34:ReasBook/Books/ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017/README.md (Contributors).
-/

import Mathlib
import Mathlib.Tactic.Recall

universe u

open scoped InnerProductSpace

/- Text 2.0.1: in a real Hilbert space, the norm induced by the inner product is the canonical
norm satisfying `‖x‖ = Real.sqrt ⟪x, x⟫_ℝ`. -/
recall norm_eq_sqrt_real_inner {F : Type u} [SeminormedAddCommGroup F] [InnerProductSpace ℝ F]
    (x : F) : ‖x‖ = Real.sqrt ⟪x, x⟫_ℝ

/- In the induced metric on a real inner product space, the distance between `x` and `y` is the
norm of their difference. -/
recall dist_eq_norm_sub {E : Type u} [SeminormedAddCommGroup E] (x y : E) :
    dist x y = ‖x - y‖
