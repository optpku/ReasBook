/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Compat
import ReasLib.Optimization.Duality.PrimalDualGap

universe u v w

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap03/Lemma_3_1_23.lean
Lemma 3.1.23. The residual estimate (3.1.85) is `f(x_N) - φ(\hat u_N) ≤ r_N`.
The local primal and dual comparison bounds make the deviations
`f(x_N) - f^*` and `φ^* - φ(\hat u_N)` nonnegative. By weak duality, their
sum is at most the primal-dual gap `f(x_N) - φ(\hat u_N)`, since the
difference is `f^* - φ^*`. The residual estimate bounds the gap by `r_N`.

The pointwise bounds apply directly to the certificate maximum in
`primal_dual_decomposition_mem_Icc_and_gap_le_of_gap_le_sSup_delta` and to the
weighted dual average in `decomposition_bounds_of_affine_model`.
-/
#check (_root_.ReasLib.Optimization.Duality.decomposition_mem_Icc_and_gap_le :
  ∀ {E : Type u} {U : Type v} {α : Type w} [AddCommGroup α] [Preorder α]
    [AddLeftMono α] [AddRightMono α]
    {f : E → α} {φ : U → α} {xN : E} {uHat : U} {fStar φStar rN : α}
    (h_primal : fStar ≤ f xN) (h_dual : φ uHat ≤ φStar)
    (h_weak_duality : φStar ≤ fStar)
    (h_gap : f xN - φ uHat ≤ rN),
    (f xN - fStar) + (φStar - φ uHat) ∈ Set.Icc 0 (f xN - φ uHat) ∧
      f xN - φ uHat ≤ rN)
