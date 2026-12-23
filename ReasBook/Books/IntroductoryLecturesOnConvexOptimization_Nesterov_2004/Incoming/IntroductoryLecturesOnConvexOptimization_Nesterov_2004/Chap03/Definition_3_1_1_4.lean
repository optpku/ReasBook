/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Compat
import ReasLib.Analysis.Convex.Combination

open scoped BigOperators

universe u v w

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap03/Definition_3_1_1_4.lean
Definition 3.1.1.4. A point is a convex combination of an indexed family when it is obtained
from a finitely supported simplex of weights on that family. -/
#check (@_root_.Convexity.IsConvexCombination :
  ∀ (R : Type u) [PartialOrder R] [Semiring R] [IsStrictOrderedRing R]
    {ι : Type v} {E : Type w} [ConvexSpace R E], (ι → E) → E → Prop)

#check (@_root_.Convexity.StdSimplex.sConvexComb_map_eq_sum :
  ∀ (R : Type u) [PartialOrder R] [Ring R] [IsStrictOrderedRing R]
    {ι : Type v} [Fintype ι] {E : Type w} [AddCommGroup E] [Module R E]
    (w : StdSimplex R ι) (points : ι → E),
    @ConvexSpace.convexCombination R E _ _ _ legacyModuleConvexSpace (w.map points) =
      ∑ i, w.weights i • points i)

#check (@_root_.Convexity.IsConvexCombination.iff_exists_coefficients :
  ∀ (R : Type u) [PartialOrder R] [Ring R] [IsStrictOrderedRing R]
    {ι : Type v} [Fintype ι] {E : Type w} [AddCommGroup E] [Module R E]
    (points : ι → E) (x : E),
    Convexity.IsConvexCombination R (space := legacyModuleConvexSpace) points x ↔
      ∃ α : ι → R, (∀ i, 0 ≤ α i) ∧ (∑ i, α i) = 1 ∧ x = ∑ i, α i • points i)
