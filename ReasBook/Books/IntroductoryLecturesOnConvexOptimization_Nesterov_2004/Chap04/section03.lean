/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Init

/-!
# Section 4.3

20 indexed items in source order. Each item links to its Lean module.

* [Definition 4.3.1](https://github.com/optpku/ReasBook/blob/v4.32.0/ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Incoming/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Chap04/Definition_4_3_1.lean)
* [Assumption 4.3.1](https://github.com/optpku/ReasBook/blob/v4.32.0/ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Incoming/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Chap04/Assumption_4_3_1.lean)
* [Definition 4.3.2](https://github.com/optpku/ReasBook/blob/v4.32.0/ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Incoming/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Chap04/Definition_4_3_2.lean)
* [Proposition 4.3.1](https://github.com/optpku/ReasBook/blob/v4.32.0/ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Incoming/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Chap04/Proposition_4_3_1.lean)
* [Proposition 4.3.2](https://github.com/optpku/ReasBook/blob/v4.32.0/ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Incoming/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Chap04/Proposition_4_3_2.lean)
* [Definition 4.3.3](https://github.com/optpku/ReasBook/blob/v4.32.0/ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Incoming/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Chap04/Definition_4_3_3.lean)
* [Lemma 4.3.1](https://github.com/optpku/ReasBook/blob/v4.32.0/ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Incoming/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Chap04/Lemma_4_3_1.lean)
* [Corollary 4.3.1](https://github.com/optpku/ReasBook/blob/v4.32.0/ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Incoming/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Chap04/Corollary_4_3_1.lean)
* [Lemma 4.3.2](https://github.com/optpku/ReasBook/blob/v4.32.0/ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Incoming/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Chap04/Lemma_4_3_2.lean)
* [Theorem 4.3.1](https://github.com/optpku/ReasBook/blob/v4.32.0/ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Incoming/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Chap04/Theorem_4_3_1.lean)
* [Definition 4.3.4](https://github.com/optpku/ReasBook/blob/v4.32.0/ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Incoming/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Chap04/Definition_4_3_4.lean)
* [Definition 4.3.5](https://github.com/optpku/ReasBook/blob/v4.32.0/ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Incoming/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Chap04/Definition_4_3_5.lean)
* [Definition 4.3.6](https://github.com/optpku/ReasBook/blob/v4.32.0/ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Incoming/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Chap04/Definition_4_3_6.lean)
* [Proposition 4.3.3](https://github.com/optpku/ReasBook/blob/v4.32.0/ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Incoming/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Chap04/Proposition_4_3_3.lean)
* [Lemma 4.3.3](https://github.com/optpku/ReasBook/blob/v4.32.0/ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Incoming/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Chap04/Lemma_4_3_3.lean)
* [Algorithm 4.3.1](https://github.com/optpku/ReasBook/blob/v4.32.0/ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Incoming/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Chap04/Algorithm_4_3_1.lean)
* [Lemma 4.3.4](https://github.com/optpku/ReasBook/blob/v4.32.0/ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Incoming/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Chap04/Lemma_4_3_4.lean)
* [Lemma 4.3.5](https://github.com/optpku/ReasBook/blob/v4.32.0/ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Incoming/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Chap04/Lemma_4_3_5.lean)
* [Theorem 4.3.2](https://github.com/optpku/ReasBook/blob/v4.32.0/ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Incoming/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Chap04/Theorem_4_3_2.lean)
* [Proposition 4.3.4](https://github.com/optpku/ReasBook/blob/v4.32.0/ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Incoming/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Chap04/Proposition_4_3_4.lean)
-/
