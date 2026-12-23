/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Init

/-!
# Section 5.3

40 indexed items in source order. Each item links to its Lean module.

* [Definition 5.3.0.1](https://github.com/optpku/ReasBook/blob/v4.32.0/ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Incoming/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Chap05/Definition_5_3_0_1.lean)
* [Definition 5.3.0.2](https://github.com/optpku/ReasBook/blob/v4.32.0/ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Incoming/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Chap05/Definition_5_3_0_2.lean)
* [Definition 5.3.1](https://github.com/optpku/ReasBook/blob/v4.32.0/ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Incoming/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Chap05/Definition_5_3_1.lean)
* [Definition 5.3.1.1](https://github.com/optpku/ReasBook/blob/v4.32.0/ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Incoming/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Chap05/Definition_5_3_1_1.lean)
* [Proposition 5.3.1](https://github.com/optpku/ReasBook/blob/v4.32.0/ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Incoming/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Chap05/Proposition_5_3_1.lean)
* [Definition 5.3.2](https://github.com/optpku/ReasBook/blob/v4.32.0/ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Incoming/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Chap05/Definition_5_3_2.lean)
* [Proposition 5.3.2](https://github.com/optpku/ReasBook/blob/v4.32.0/ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Incoming/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Chap05/Proposition_5_3_2.lean)
* [Proposition 5.3.3](https://github.com/optpku/ReasBook/blob/v4.32.0/ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Incoming/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Chap05/Proposition_5_3_3.lean)
* [Lemma 5.3.1](https://github.com/optpku/ReasBook/blob/v4.32.0/ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Incoming/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Chap05/Lemma_5_3_1.lean)
* [Proposition 5.3.4](https://github.com/optpku/ReasBook/blob/v4.32.0/ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Incoming/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Chap05/Proposition_5_3_4.lean)
* [Example 5.3.1.1](https://github.com/optpku/ReasBook/blob/v4.32.0/ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Incoming/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Chap05/Example_5_3_1_1.lean)
* [Example 5.3.1.2](https://github.com/optpku/ReasBook/blob/v4.32.0/ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Incoming/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Chap05/Example_5_3_1_2.lean)
* [Example 5.3.1.3](https://github.com/optpku/ReasBook/blob/v4.32.0/ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Incoming/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Chap05/Example_5_3_1_3.lean)
* [Example 5.3.1.4](https://github.com/optpku/ReasBook/blob/v4.32.0/ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Incoming/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Chap05/Example_5_3_1_4.lean)
* [Theorem 5.3.1](https://github.com/optpku/ReasBook/blob/v4.32.0/ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Incoming/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Chap05/Theorem_5_3_1.lean)
* [Theorem 5.3.2](https://github.com/optpku/ReasBook/blob/v4.32.0/ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Incoming/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Chap05/Theorem_5_3_2.lean)
* [Theorem 5.3.3](https://github.com/optpku/ReasBook/blob/v4.32.0/ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Incoming/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Chap05/Theorem_5_3_3.lean)
* [Theorem 5.3.4](https://github.com/optpku/ReasBook/blob/v4.32.0/ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Incoming/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Chap05/Theorem_5_3_4.lean)
* [Theorem 5.3.5](https://github.com/optpku/ReasBook/blob/v4.32.0/ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Incoming/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Chap05/Theorem_5_3_5.lean)
* [Corollary 5.3.1](https://github.com/optpku/ReasBook/blob/v4.32.0/ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Incoming/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Chap05/Corollary_5_3_1.lean)
* [Theorem 5.3.6](https://github.com/optpku/ReasBook/blob/v4.32.0/ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Incoming/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Chap05/Theorem_5_3_6.lean)
* [Theorem 5.3.7](https://github.com/optpku/ReasBook/blob/v4.32.0/ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Incoming/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Chap05/Theorem_5_3_7.lean)
* [Corollary 5.3.2](https://github.com/optpku/ReasBook/blob/v4.32.0/ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Incoming/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Chap05/Corollary_5_3_2.lean)
* [Corollary 5.3.3](https://github.com/optpku/ReasBook/blob/v4.32.0/ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Incoming/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Chap05/Corollary_5_3_3.lean)
* [Theorem 5.3.8](https://github.com/optpku/ReasBook/blob/v4.32.0/ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Incoming/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Chap05/Theorem_5_3_8.lean)
* [Definition 5.3.3](https://github.com/optpku/ReasBook/blob/v4.32.0/ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Incoming/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Chap05/Definition_5_3_3.lean)
* [Theorem 5.3.9](https://github.com/optpku/ReasBook/blob/v4.32.0/ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Incoming/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Chap05/Theorem_5_3_9.lean)
* [Corollary 5.3.4](https://github.com/optpku/ReasBook/blob/v4.32.0/ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Incoming/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Chap05/Corollary_5_3_4.lean)
* [Theorem 5.3.10](https://github.com/optpku/ReasBook/blob/v4.32.0/ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Incoming/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Chap05/Theorem_5_3_10.lean)
* [Lemma 5.3.2](https://github.com/optpku/ReasBook/blob/v4.32.0/ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Incoming/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Chap05/Lemma_5_3_2.lean)
* [Definition 5.3.4.1](https://github.com/optpku/ReasBook/blob/v4.32.0/ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Incoming/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Chap05/Definition_5_3_4_1.lean)
* [Theorem 5.3.11](https://github.com/optpku/ReasBook/blob/v4.32.0/ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Incoming/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Chap05/Theorem_5_3_11.lean)
* [Definition 5.3.5.1](https://github.com/optpku/ReasBook/blob/v4.32.0/ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Incoming/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Chap05/Definition_5_3_5_1.lean)
* [Definition 5.3.5.2](https://github.com/optpku/ReasBook/blob/v4.32.0/ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Incoming/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Chap05/Definition_5_3_5_2.lean)
* [Lemma 5.3.3](https://github.com/optpku/ReasBook/blob/v4.32.0/ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Incoming/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Chap05/Lemma_5_3_3.lean)
* [Definition 5.3.5.3](https://github.com/optpku/ReasBook/blob/v4.32.0/ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Incoming/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Chap05/Definition_5_3_5_3.lean)
* [Theorem 5.3.12](https://github.com/optpku/ReasBook/blob/v4.32.0/ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Incoming/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Chap05/Theorem_5_3_12.lean)
* [Proposition 5.3.6.1](https://github.com/optpku/ReasBook/blob/v4.32.0/ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Incoming/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Chap05/Proposition_5_3_6_1.lean)
* [Proposition 5.3.6.2](https://github.com/optpku/ReasBook/blob/v4.32.0/ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Incoming/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Chap05/Proposition_5_3_6_2.lean)
* [Definition 5.3.6.1](https://github.com/optpku/ReasBook/blob/v4.32.0/ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Incoming/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Chap05/Definition_5_3_6_1.lean)
-/
