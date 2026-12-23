/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Compat
import ReasLib.Optimization.OracleLocality

-- Declarations for this item will be appended below by the statement pipeline.

universe u v w

variable {Problem : Type u} {Query : Type v} {Answer : Type w}

/- Definition 1.2.8 is a recall item in the Chapter 1 black-box optimization-oracle domain.
The canonical owner is the curried class-oracle type `Problem → Query → Answer`; fixed-problem
evaluations `oracle problem : Query → Answer` and locality predicates such as
`OptimizationOracle.IsLocal` are derived views built on top of this owner. -/

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap01/Definition_1_2_8.lean
Definition 1.2.8: an optimization oracle for problem instances in `Problem` and query points in
`Query` is just a curried answer rule `Problem → Query → Answer`. -/
#check ((Problem → Query → Answer) : Type (max u (max v w)))

/- The last sentence of Definition 1.2.8 specifies locality. The data relation
says when the two instances agree on a neighborhood of the given query. -/
variable (oracle : Problem → Query → Answer)
variable (near : Problem → Problem → Query → Prop)
#check (OptimizationOracle.IsLocal oracle near : Prop)
#check (show OptimizationOracle.IsLocal oracle near ↔
  ∀ ⦃p q x⦄, near p q x → oracle p x = oracle q x from Iff.rfl)
