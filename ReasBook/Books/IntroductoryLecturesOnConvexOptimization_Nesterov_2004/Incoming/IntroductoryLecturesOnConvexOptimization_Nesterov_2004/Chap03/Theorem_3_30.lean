/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Compat
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap03.Theorem_3_1_1_3
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap03.Theorem_3_1_2_3
import ReasLib.Analysis.Convex.PartialInfimum

universe u v

open scoped ConvexAnalysis

#check (_root_.partialInfProjection_univ_le_apply : ∀ {X : Type u} {Y : Type v}
    (F : X × Y → EReal) (x : X) (y : Y),
    partialInfProjection Set.univ F x ≤ F (x, y))

#check (_root_.mem_finite_slice_of_partialInfProjection_le : ∀ {X : Type u} {Y : Type v}
    {F : X × Y → EReal} {x : X} {y : Y} {r : ℝ}
    (hx : x ∈ dom (partialInfProjection Set.univ F)) (hxy : F (x, y) ≤ (r : EReal)),
    x ∈ dom (fun x : X ↦ F (x, y)))

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap03/Theorem_3_30.lean
Theorem 3.30 describes the sublevel sets of the unconstrained infimal projection of an
extended-real objective. At a real level `λ`, the full `EReal` comparison includes fibers
whose infimum is `⊥`. The pointwise form gives an approximate slice witness for every
positive extended-real tolerance `ε`. Intersecting with the projection's `dom` gives the
finite-value form of the real sublevel set, where each approximate witness can be chosen
in the corresponding slice's `dom`. Here `dom` excludes both infinities. -/
#check (_root_.partialInfProjection_univ_sublevel_eq : ∀ {X : Type u} {Y : Type v}
    (F : X × Y → EReal) (level : ℝ),
    {x | partialInfProjection Set.univ F x ≤ (level : EReal)} =
      ⋂ (ε : EReal) (_ : 0 < ε), ⋃ y : Y, {x | F (x, y) ≤ (level : EReal) + ε})

#check (_root_.partialInfProjection_univ_le_iff : ∀ {X : Type u} {Y : Type v}
    (F : X × Y → EReal) (x : X) (level : ℝ),
    partialInfProjection Set.univ F x ≤ (level : EReal) ↔
      ∀ ε : EReal, 0 < ε → ∃ y : Y, F (x, y) ≤ (level : EReal) + ε)

#check (_root_.partialInfProjection_univ_finiteSublevel_eq : ∀ {X : Type u} {Y : Type v}
    (F : X × Y → EReal) (level : ℝ),
    {x | x ∈ dom (partialInfProjection Set.univ F) ∧ partialInfProjection Set.univ F x ≤ level} =
      dom (partialInfProjection Set.univ F) ∩
        ⋂ (ε : EReal) (_ : 0 < ε), ⋃ y : Y,
          {x | x ∈ dom (fun x : X ↦ F (x, y)) ∧ F (x, y) ≤ (level : EReal) + ε})
