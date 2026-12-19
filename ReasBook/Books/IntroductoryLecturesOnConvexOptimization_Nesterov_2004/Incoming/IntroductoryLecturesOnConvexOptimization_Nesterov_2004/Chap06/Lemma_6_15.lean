/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Compat
import ReasLib.Analysis.SumIntegralComparisons

open scoped BigOperators Interval

/-
Lemma 6.15 lies in the one-dimensional interval-integral / convex-sampling domain.

Sampled owner-style declarations:
- `AntitoneOn.integral_le_sum` and `AntitoneOn.sum_le_integral` in
  `Mathlib/Analysis/SumIntegralComparisons`, the canonical left/right endpoint comparison lemmas
  for monotone samples against interval integrals;
- `intervalIntegral.sum_integral_adjacent_intervals`, the canonical owner for decomposing an
  interval integral into unit cells;
- `ConvexOn.map_sum_le` in `Mathlib/Analysis/Convex/Jensen`, the canonical finite Jensen owner for
  midpoint estimates of convex functions.

Best owner abstraction:
- source-facing: the textbook sandwich estimate for the integer samples of a decreasing convex
  function;
- core/canonical: `AntitoneOn`, `ConvexOn`, `intervalIntegral`, and Jensen-style midpoint bounds;
- bridge/view: the centered unit intervals `[k - 1 / 2, k + 1 / 2]`, whose midpoint is the sample
  point `k`.

Primitive data:
- `ξ : ℝ → ℝ`;
- integer endpoints `a ≤ b`.

Derived API:
- the sample sum `∑ k ∈ Finset.Icc a b, ξ k`;
- the two canonical interval integrals bounding that sum.
-/

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap06/Lemma_6_15.lean: The integer sample sum is bounded below by the
left-endpoint antitone comparison and above by the convex midpoint comparison. -/
#check (_root_.sum_int_Icc_mem_Icc_integrals_of_antitoneOn_convexOn :
  ∀ (ξ : ℝ → ℝ) (a b : ℤ) (hab : a ≤ b)
    (hantitone : AntitoneOn ξ (Set.Icc (a : ℝ) ((b : ℝ) + 1)))
    (hconvex :
      ConvexOn ℝ (Set.Icc ((a : ℝ) - (1 / 2 : ℝ)) ((b : ℝ) + (1 / 2 : ℝ))) ξ),
    (∑ k ∈ Finset.Icc a b, ξ (k : ℝ)) ∈
      Set.Icc
        (∫ x in (a : ℝ)..((b : ℝ) + 1), ξ x)
        (∫ x in ((a : ℝ) - (1 / 2 : ℝ))..((b : ℝ) + (1 / 2 : ℝ)), ξ x))
