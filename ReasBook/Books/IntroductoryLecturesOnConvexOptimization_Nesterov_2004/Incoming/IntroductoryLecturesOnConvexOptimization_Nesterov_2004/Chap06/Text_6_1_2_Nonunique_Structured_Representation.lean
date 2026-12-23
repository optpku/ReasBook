/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap03.Definition_3_1_1_3
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap06.Definition_6_1
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap06.Definition_6_6
import ReasLib.Optimization.Problems.StructuredObjective.Fenchel

open scoped ConvexAnalysis

universe u

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

/- Text 6.1.2 describes a Fenchel-conjugate representation of a real-valued objective `f`
using a structured model on `E` and its continuous dual. The smooth part is zero, the linear
term is the canonical evaluation map `x ↦ (s ↦ s x)`, and the dual set and penalty are the
effective domain and real part of the continuous-dual Fenchel conjugate of `f`. -/

/- The canonical double-dual inclusion is the structured linear term used in the Fenchel
representation. -/
#check (_root_.NormedSpace.inclusionInDoubleDual ℝ E :
  E →L[ℝ] StrongDual ℝ (StrongDual ℝ E))

/- Text 6.1.2, bridge form: under these field equalities, the structured model's objective
is the Fenchel-conjugate supremum. -/
#check (_root_.StructuredObjectiveModel.objective_eq_fenchelSup :
  ∀ (f : E → ℝ) (problem : StructuredObjectiveModel E (StrongDual ℝ E))
    (x : problem.primalSet)
    (hsmooth : problem.smoothPart = 0)
    (hdualSet : problem.dualSet = dom (strongFenchelConjugate f))
    (hlinear : problem.linearMap = NormedSpace.inclusionInDoubleDual ℝ E)
    (hdualPenalty : problem.dualPenalty = extendedRealRealPart (strongFenchelConjugate f)),
    problem.objective x =
      sSup
        ((fun s : StrongDual ℝ E ↦
            ((NormedSpace.inclusionInDoubleDual ℝ E x s -
                extendedRealRealPart (strongFenchelConjugate f) s : ℝ) :
              EReal)) ''
          dom (strongFenchelConjugate f)))

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap06/Text_6_1_2_Nonunique_Structured_Representation.lean
Text 6.1.2-Nonunique Structured Representation: whenever the Fenchel-conjugate formula
represents the objective `f` at `x`, the same value is the canonical Chapter 6 objective of any
structured model carrying exactly that Fenchel data. -/
#check (_root_.StructuredObjectiveModel.objective_eq_of_eq_fenchelSup :
  ∀ (f : E → ℝ) (problem : StructuredObjectiveModel E (StrongDual ℝ E))
    (x : problem.primalSet)
    (hsmooth : problem.smoothPart = 0)
    (hdualSet : problem.dualSet = dom (strongFenchelConjugate f))
    (hlinear : problem.linearMap = NormedSpace.inclusionInDoubleDual ℝ E)
    (hdualPenalty : problem.dualPenalty = extendedRealRealPart (strongFenchelConjugate f))
    (hf :
      ((f x : ℝ) : EReal) =
        sSup
          ((fun s : StrongDual ℝ E ↦
              ((NormedSpace.inclusionInDoubleDual ℝ E x s -
                  extendedRealRealPart (strongFenchelConjugate f) s : ℝ) :
                EReal)) ''
            dom (strongFenchelConjugate f))),
    problem.objective x = (f x : EReal))
