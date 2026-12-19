/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Compat
import ReasLib.Analysis.Convex.Combination

open scoped BigOperators

universe u v w

#check (@_root_.StdSimplex.IsStrict :
  ∀ {R : Type u} [PartialOrder R] [Semiring R]
    {ι : Type v}, StdSimplex R ι → Prop)

#check (@_root_.StdSimplex.Strict :
  ∀ (R : Type u) [PartialOrder R] [Semiring R] [IsStrictOrderedRing R],
    Type v → Type (max u v))

#check (@_root_.StdSimplex.Strict.finite :
  ∀ {R : Type u} [PartialOrder R] [Semiring R] [IsStrictOrderedRing R]
    {ι : Type v}, StdSimplex.Strict R ι → Finite ι)

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap03/Definition_3_4.lean
Definition 3.4. A point is a strict convex combination of an indexed family when it is
the canonical convex combination associated to a simplex with strictly positive weights
at every index. The strict simplex witness already forces the index type to be finite.
For a finite family in a module, the combination is the weighted sum with strictly
positive coefficients summing to one. Forgetting strict positivity gives the ordinary
convex combination of the same family from Definition 3.1.1.4. -/
#check (@_root_.Convexity.IsStrictConvexCombination :
  ∀ (R : Type u) [PartialOrder R] [Semiring R] [IsStrictOrderedRing R]
    {ι : Type v} {E : Type w} [ConvexSpace R E], (ι → E) → E → Prop)

#check (@_root_.Convexity.IsStrictConvexCombination.isConvexCombination :
  ∀ (R : Type u) [PartialOrder R] [Semiring R] [IsStrictOrderedRing R]
    {ι : Type v} {E : Type w} [ConvexSpace R E] {points : ι → E} {x : E},
    Convexity.IsStrictConvexCombination R points x → Convexity.IsConvexCombination R points x)

#check (@_root_.Convexity.IsStrictConvexCombination.iff_exists_coefficients :
  ∀ (R : Type u) [PartialOrder R] [Ring R] [IsStrictOrderedRing R]
    {ι : Type v} [Fintype ι] {E : Type w} [AddCommGroup E] [Module R E]
    (points : ι → E) (x : E),
    Convexity.IsStrictConvexCombination R (space := legacyModuleConvexSpace) points x ↔
      ∃ α : ι → R, (∀ i, 0 < α i) ∧ (∑ i, α i) = 1 ∧ x = ∑ i, α i • points i)
