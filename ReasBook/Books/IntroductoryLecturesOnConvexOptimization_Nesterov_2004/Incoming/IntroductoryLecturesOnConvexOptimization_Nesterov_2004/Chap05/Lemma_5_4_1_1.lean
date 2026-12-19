/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/


import Mathlib.Tactic.Recall
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap05.Theorem_5_4_1_1

/-!
# Scalar barrier parameter bounds

Theorem 5.4.1.1 uses precisely this scalar lemma in its affine
restriction. Import the proof once, with the frontier growth that
justifies use of the open Dikin ellipsoid.
-/

recall selfConcordantBarrier_one_le_kappa_and_kappa_le_parameter_of_self_and_boundaryGrowth
recall selfConcordantBarrier_one_le_kappa_and_kappa_le_parameter
