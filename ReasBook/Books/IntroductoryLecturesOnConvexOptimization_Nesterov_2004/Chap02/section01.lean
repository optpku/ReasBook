/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Init

/-!
# Section 2.1

60 indexed items in source order. Each item links to its Lean module.

* [Definition 2.1](https://github.com/optpku/ReasBook/blob/v4.32.0/ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Incoming/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Chap02/Definition_2_1.lean)
* [Definition 2.2](https://github.com/optpku/ReasBook/blob/v4.32.0/ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Incoming/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Chap02/Definition_2_2.lean)
* [Definition 2.3](https://github.com/optpku/ReasBook/blob/v4.32.0/ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Incoming/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Chap02/Definition_2_3.lean)
* [Definition 2.4](https://github.com/optpku/ReasBook/blob/v4.32.0/ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Incoming/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Chap02/Definition_2_4.lean)
* [Theorem 2.1](https://github.com/optpku/ReasBook/blob/v4.32.0/ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Incoming/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Chap02/Theorem_2_1.lean)
* [Lemma 2.1](https://github.com/optpku/ReasBook/blob/v4.32.0/ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Incoming/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Chap02/Lemma_2_1.lean)
* [Lemma 2.2](https://github.com/optpku/ReasBook/blob/v4.32.0/ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Incoming/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Chap02/Lemma_2_2.lean)
* [Theorem 2.2](https://github.com/optpku/ReasBook/blob/v4.32.0/ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Incoming/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Chap02/Theorem_2_2.lean)
* [Theorem 2.3](https://github.com/optpku/ReasBook/blob/v4.32.0/ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Incoming/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Chap02/Theorem_2_3.lean)
* [Theorem 2.4](https://github.com/optpku/ReasBook/blob/v4.32.0/ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Incoming/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Chap02/Theorem_2_4.lean)
* [Definition 2.5](https://github.com/optpku/ReasBook/blob/v4.32.0/ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Incoming/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Chap02/Definition_2_5.lean)
* [Proposition 2.1](https://github.com/optpku/ReasBook/blob/v4.32.0/ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Incoming/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Chap02/Proposition_2_1.lean)
* [Definition 2.6](https://github.com/optpku/ReasBook/blob/v4.32.0/ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Incoming/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Chap02/Definition_2_6.lean)
* [Lemma 2.3](https://github.com/optpku/ReasBook/blob/v4.32.0/ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Incoming/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Chap02/Lemma_2_3.lean)
* [Lemma 2.4](https://github.com/optpku/ReasBook/blob/v4.32.0/ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Incoming/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Chap02/Lemma_2_4.lean)
* [Theorem 2.5](https://github.com/optpku/ReasBook/blob/v4.32.0/ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Incoming/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Chap02/Theorem_2_5.lean)
* [Theorem 2.6](https://github.com/optpku/ReasBook/blob/v4.32.0/ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Incoming/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Chap02/Theorem_2_6.lean)
* [Definition 2.7](https://github.com/optpku/ReasBook/blob/v4.32.0/ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Incoming/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Chap02/Definition_2_7.lean)
* [Example 2.1.1.1](https://github.com/optpku/ReasBook/blob/v4.32.0/ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Incoming/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Chap02/Example_2_1_1_1.lean)
* [Example 2.1.1.2](https://github.com/optpku/ReasBook/blob/v4.32.0/ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Incoming/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Chap02/Example_2_1_1_2.lean)
* [Example 2.1.1.3](https://github.com/optpku/ReasBook/blob/v4.32.0/ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Incoming/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Chap02/Example_2_1_1_3.lean)
* [Example 2.1.1.4](https://github.com/optpku/ReasBook/blob/v4.32.0/ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Incoming/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Chap02/Example_2_1_1_4.lean)
* [Definition 2.8](https://github.com/optpku/ReasBook/blob/v4.32.0/ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Incoming/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Chap02/Definition_2_8.lean)
* [Definition 2.9](https://github.com/optpku/ReasBook/blob/v4.32.0/ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Incoming/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Chap02/Definition_2_9.lean)
* [Definition 2.10](https://github.com/optpku/ReasBook/blob/v4.32.0/ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Incoming/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Chap02/Definition_2_10.lean)
* [Proposition 2.2](https://github.com/optpku/ReasBook/blob/v4.32.0/ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Incoming/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Chap02/Proposition_2_2.lean)
* [Definition 2.11](https://github.com/optpku/ReasBook/blob/v4.32.0/ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Incoming/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Chap02/Definition_2_11.lean)
* [Definition 2.12](https://github.com/optpku/ReasBook/blob/v4.32.0/ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Incoming/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Chap02/Definition_2_12.lean)
* [Lemma 2.5](https://github.com/optpku/ReasBook/blob/v4.32.0/ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Incoming/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Chap02/Lemma_2_5.lean)
* [Theorem 2.7](https://github.com/optpku/ReasBook/blob/v4.32.0/ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Incoming/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Chap02/Theorem_2_7.lean)
* [Theorem 2.8](https://github.com/optpku/ReasBook/blob/v4.32.0/ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Incoming/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Chap02/Theorem_2_8.lean)
* [Text 2.11](https://github.com/optpku/ReasBook/blob/v4.32.0/ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Incoming/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Chap02/Text_2_11.lean)
* [Text 2.13](https://github.com/optpku/ReasBook/blob/v4.32.0/ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Incoming/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Chap02/Text_2_13.lean)
* [Text 2.14](https://github.com/optpku/ReasBook/blob/v4.32.0/ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Incoming/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Chap02/Text_2_14.lean)
* [Text 2.15](https://github.com/optpku/ReasBook/blob/v4.32.0/ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Incoming/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Chap02/Text_2_15.lean)
* [Text 2.16](https://github.com/optpku/ReasBook/blob/v4.32.0/ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Incoming/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Chap02/Text_2_16.lean)
* [Definition 2.13](https://github.com/optpku/ReasBook/blob/v4.32.0/ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Incoming/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Chap02/Definition_2_13.lean)
* [Definition 2.14](https://github.com/optpku/ReasBook/blob/v4.32.0/ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Incoming/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Chap02/Definition_2_14.lean)
* [Theorem 2.9](https://github.com/optpku/ReasBook/blob/v4.32.0/ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Incoming/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Chap02/Theorem_2_9.lean)
* [Lemma 2.6](https://github.com/optpku/ReasBook/blob/v4.32.0/ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Incoming/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Chap02/Lemma_2_6.lean)
* [Proposition 2.3](https://github.com/optpku/ReasBook/blob/v4.32.0/ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Incoming/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Chap02/Proposition_2_3.lean)
* [Theorem 2.10](https://github.com/optpku/ReasBook/blob/v4.32.0/ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Incoming/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Chap02/Theorem_2_10.lean)
* [Theorem 2.11](https://github.com/optpku/ReasBook/blob/v4.32.0/ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Incoming/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Chap02/Theorem_2_11.lean)
* [Theorem 2.12](https://github.com/optpku/ReasBook/blob/v4.32.0/ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Incoming/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Chap02/Theorem_2_12.lean)
* [Definition 2.15](https://github.com/optpku/ReasBook/blob/v4.32.0/ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Incoming/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Chap02/Definition_2_15.lean)
* [Proposition 2.4](https://github.com/optpku/ReasBook/blob/v4.32.0/ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Incoming/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Chap02/Proposition_2_4.lean)
* [Proposition 2.5](https://github.com/optpku/ReasBook/blob/v4.32.0/ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Incoming/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Chap02/Proposition_2_5.lean)
* [Definition 2.16](https://github.com/optpku/ReasBook/blob/v4.32.0/ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Incoming/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Chap02/Definition_2_16.lean)
* [Theorem 2.13](https://github.com/optpku/ReasBook/blob/v4.32.0/ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Incoming/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Chap02/Theorem_2_13.lean)
* [Definition 2.17](https://github.com/optpku/ReasBook/blob/v4.32.0/ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Incoming/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Chap02/Definition_2_17.lean)
* [Definition 2.18](https://github.com/optpku/ReasBook/blob/v4.32.0/ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Incoming/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Chap02/Definition_2_18.lean)
* [Proposition 2.6](https://github.com/optpku/ReasBook/blob/v4.32.0/ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Incoming/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Chap02/Proposition_2_6.lean)
* [Proposition 2.7](https://github.com/optpku/ReasBook/blob/v4.32.0/ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Incoming/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Chap02/Proposition_2_7.lean)
* [Theorem 2.14](https://github.com/optpku/ReasBook/blob/v4.32.0/ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Incoming/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Chap02/Theorem_2_14.lean)
* [Definition 2.19](https://github.com/optpku/ReasBook/blob/v4.32.0/ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Incoming/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Chap02/Definition_2_19.lean)
* [Algorithm 2.1](https://github.com/optpku/ReasBook/blob/v4.32.0/ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Incoming/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Chap02/Algorithm_2_1.lean)
* [Theorem 2.15](https://github.com/optpku/ReasBook/blob/v4.32.0/ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Incoming/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Chap02/Theorem_2_15.lean)
* [Theorem 2.16](https://github.com/optpku/ReasBook/blob/v4.32.0/ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Incoming/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Chap02/Theorem_2_16.lean)
* [Theorem 2.17](https://github.com/optpku/ReasBook/blob/v4.32.0/ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Incoming/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Chap02/Theorem_2_17.lean)
* [Theorem 2.18](https://github.com/optpku/ReasBook/blob/v4.32.0/ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Incoming/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Chap02/Theorem_2_18.lean)
-/
