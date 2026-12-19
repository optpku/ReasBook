/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Init

/-!
# Section 1.2

55 indexed items in source order. Each item links to its Lean module.

* [Definition 1.4.1](https://github.com/optpku/ReasBook/blob/v4.32.0/ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Incoming/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Chap01/Definition_1_4_1.lean)
* [Proposition 1.4.2](https://github.com/optpku/ReasBook/blob/v4.32.0/ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Incoming/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Chap01/Proposition_1_4_2.lean)
* [Definition 1.4.3](https://github.com/optpku/ReasBook/blob/v4.32.0/ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Incoming/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Chap01/Definition_1_4_3.lean)
* [Definition 1.4.4](https://github.com/optpku/ReasBook/blob/v4.32.0/ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Incoming/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Chap01/Definition_1_4_4.lean)
* [Proposition 1.4.5](https://github.com/optpku/ReasBook/blob/v4.32.0/ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Incoming/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Chap01/Proposition_1_4_5.lean)
* [Definition 1.4.6](https://github.com/optpku/ReasBook/blob/v4.32.0/ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Incoming/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Chap01/Definition_1_4_6.lean)
* [Definition 1.4.7](https://github.com/optpku/ReasBook/blob/v4.32.0/ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Incoming/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Chap01/Definition_1_4_7.lean)
* [Definition 1.4.8](https://github.com/optpku/ReasBook/blob/v4.32.0/ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Incoming/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Chap01/Definition_1_4_8.lean)
* [Definition 1.4.9](https://github.com/optpku/ReasBook/blob/v4.32.0/ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Incoming/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Chap01/Definition_1_4_9.lean)
* [Lemma 1.4.10](https://github.com/optpku/ReasBook/blob/v4.32.0/ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Incoming/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Chap01/Lemma_1_4_10.lean)
* [Definition 1.4.11](https://github.com/optpku/ReasBook/blob/v4.32.0/ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Incoming/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Chap01/Definition_1_4_11.lean)
* [Proposition 1.4.12](https://github.com/optpku/ReasBook/blob/v4.32.0/ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Incoming/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Chap01/Proposition_1_4_12.lean)
* [Theorem 1.4.13](https://github.com/optpku/ReasBook/blob/v4.32.0/ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Incoming/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Chap01/Theorem_1_4_13.lean)
* [Theorem 1.4.14](https://github.com/optpku/ReasBook/blob/v4.32.0/ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Incoming/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Chap01/Theorem_1_4_14.lean)
* [Definition 1.4.15](https://github.com/optpku/ReasBook/blob/v4.32.0/ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Incoming/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Chap01/Definition_1_4_15.lean)
* [Definition 1.4.16](https://github.com/optpku/ReasBook/blob/v4.32.0/ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Incoming/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Chap01/Definition_1_4_16.lean)
* [Definition 1.4.17](https://github.com/optpku/ReasBook/blob/v4.32.0/ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Incoming/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Chap01/Definition_1_4_17.lean)
* [Definition 1.4.18](https://github.com/optpku/ReasBook/blob/v4.32.0/ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Incoming/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Chap01/Definition_1_4_18.lean)
* [Theorem 1.4.19](https://github.com/optpku/ReasBook/blob/v4.32.0/ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Incoming/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Chap01/Theorem_1_4_19.lean)
* [Theorem 1.4.20](https://github.com/optpku/ReasBook/blob/v4.32.0/ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Incoming/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Chap01/Theorem_1_4_20.lean)
* [Theorem 1.4.21](https://github.com/optpku/ReasBook/blob/v4.32.0/ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Incoming/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Chap01/Theorem_1_4_21.lean)
* [Definition 1.5.1](https://github.com/optpku/ReasBook/blob/v4.32.0/ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Incoming/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Chap01/Definition_1_5_1.lean)
* [Definition 1.5.2](https://github.com/optpku/ReasBook/blob/v4.32.0/ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Incoming/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Chap01/Definition_1_5_2.lean)
* [Definition 1.5.3](https://github.com/optpku/ReasBook/blob/v4.32.0/ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Incoming/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Chap01/Definition_1_5_3.lean)
* [Lemma 1.5.4](https://github.com/optpku/ReasBook/blob/v4.32.0/ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Incoming/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Chap01/Lemma_1_5_4.lean)
* [Proposition 1.5.5](https://github.com/optpku/ReasBook/blob/v4.32.0/ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Incoming/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Chap01/Proposition_1_5_5.lean)
* [Proposition 1.5.6](https://github.com/optpku/ReasBook/blob/v4.32.0/ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Incoming/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Chap01/Proposition_1_5_6.lean)
* [Proposition 1.5.7](https://github.com/optpku/ReasBook/blob/v4.32.0/ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Incoming/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Chap01/Proposition_1_5_7.lean)
* [Proposition 1.5.8](https://github.com/optpku/ReasBook/blob/v4.32.0/ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Incoming/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Chap01/Proposition_1_5_8.lean)
* [Proposition 1.5.9](https://github.com/optpku/ReasBook/blob/v4.32.0/ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Incoming/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Chap01/Proposition_1_5_9.lean)
* [Lemma 1.5.10](https://github.com/optpku/ReasBook/blob/v4.32.0/ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Incoming/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Chap01/Lemma_1_5_10.lean)
* [Lemma 1.5.11](https://github.com/optpku/ReasBook/blob/v4.32.0/ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Incoming/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Chap01/Lemma_1_5_11.lean)
* [Theorem 1.5.12](https://github.com/optpku/ReasBook/blob/v4.32.0/ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Incoming/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Chap01/Theorem_1_5_12.lean)
* [Algorithm 1.6.1](https://github.com/optpku/ReasBook/blob/v4.32.0/ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Incoming/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Chap01/Algorithm_1_6_1.lean)
* [Definition 1.6.2](https://github.com/optpku/ReasBook/blob/v4.32.0/ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Incoming/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Chap01/Definition_1_6_2.lean)
* [Definition 1.6.3](https://github.com/optpku/ReasBook/blob/v4.32.0/ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Incoming/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Chap01/Definition_1_6_3.lean)
* [Definition 1.6.4](https://github.com/optpku/ReasBook/blob/v4.32.0/ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Incoming/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Chap01/Definition_1_6_4.lean)
* [Definition 1.6.5](https://github.com/optpku/ReasBook/blob/v4.32.0/ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Incoming/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Chap01/Definition_1_6_5.lean)
* [Lemma 1.6.6](https://github.com/optpku/ReasBook/blob/v4.32.0/ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Incoming/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Chap01/Lemma_1_6_6.lean)
* [Proposition 1.6.7](https://github.com/optpku/ReasBook/blob/v4.32.0/ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Incoming/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Chap01/Proposition_1_6_7.lean)
* [Theorem 1.6.8](https://github.com/optpku/ReasBook/blob/v4.32.0/ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Incoming/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Chap01/Theorem_1_6_8.lean)
* [Definition 1.6.9](https://github.com/optpku/ReasBook/blob/v4.32.0/ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Incoming/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Chap01/Definition_1_6_9.lean)
* [Proposition 1.6.10](https://github.com/optpku/ReasBook/blob/v4.32.0/ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Incoming/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Chap01/Proposition_1_6_10.lean)
* [Example 1.6.11](https://github.com/optpku/ReasBook/blob/v4.32.0/ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Incoming/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Chap01/Example_1_6_11.lean)
* [Proposition 1.6.12](https://github.com/optpku/ReasBook/blob/v4.32.0/ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Incoming/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Chap01/Proposition_1_6_12.lean)
* [Proposition 1.6.13](https://github.com/optpku/ReasBook/blob/v4.32.0/ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Incoming/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Chap01/Proposition_1_6_13.lean)
* [Theorem 1.6.14](https://github.com/optpku/ReasBook/blob/v4.32.0/ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Incoming/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Chap01/Theorem_1_6_14.lean)
* [Theorem 1.6.15](https://github.com/optpku/ReasBook/blob/v4.32.0/ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Incoming/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Chap01/Theorem_1_6_15.lean)
* [Algorithm 1.7.1](https://github.com/optpku/ReasBook/blob/v4.32.0/ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Incoming/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Chap01/Algorithm_1_7_1.lean)
* [Algorithm 1.7.2](https://github.com/optpku/ReasBook/blob/v4.32.0/ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Incoming/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Chap01/Algorithm_1_7_2.lean)
* [Example 1.7.3](https://github.com/optpku/ReasBook/blob/v4.32.0/ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Incoming/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Chap01/Example_1_7_3.lean)
* [Proposition 1.7.4](https://github.com/optpku/ReasBook/blob/v4.32.0/ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Incoming/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Chap01/Proposition_1_7_4.lean)
* [Proposition 1.7.5](https://github.com/optpku/ReasBook/blob/v4.32.0/ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Incoming/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Chap01/Proposition_1_7_5.lean)
* [Proposition 1.7.6](https://github.com/optpku/ReasBook/blob/v4.32.0/ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Incoming/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Chap01/Proposition_1_7_6.lean)
* [Theorem 1.7.7](https://github.com/optpku/ReasBook/blob/v4.32.0/ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Incoming/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Chap01/Theorem_1_7_7.lean)
-/
