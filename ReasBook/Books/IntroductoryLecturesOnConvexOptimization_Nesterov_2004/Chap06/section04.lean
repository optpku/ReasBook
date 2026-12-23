/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Init

/-!
# Section 6.4

49 indexed items in source order. Each item links to its Lean module.

* [Definition 6.50](https://github.com/optpku/ReasBook/blob/v4.32.0/ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Incoming/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Chap06/Definition_6_50.lean)
* [Definition 6.51](https://github.com/optpku/ReasBook/blob/v4.32.0/ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Incoming/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Chap06/Definition_6_51.lean)
* [Proposition 6.39](https://github.com/optpku/ReasBook/blob/v4.32.0/ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Incoming/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Chap06/Proposition_6_39.lean)
* [Proposition 6.40](https://github.com/optpku/ReasBook/blob/v4.32.0/ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Incoming/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Chap06/Proposition_6_40.lean)
* [Theorem 6.11](https://github.com/optpku/ReasBook/blob/v4.32.0/ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Incoming/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Chap06/Theorem_6_11.lean)
* [Definition 6.52](https://github.com/optpku/ReasBook/blob/v4.32.0/ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Incoming/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Chap06/Definition_6_52.lean)
* [Proposition 6.41](https://github.com/optpku/ReasBook/blob/v4.32.0/ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Incoming/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Chap06/Proposition_6_41.lean)
* [Lemma 6.15](https://github.com/optpku/ReasBook/blob/v4.32.0/ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Incoming/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Chap06/Lemma_6_15.lean)
* [Algorithm 6.4](https://github.com/optpku/ReasBook/blob/v4.32.0/ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Incoming/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Chap06/Algorithm_6_4.lean)
* [Definition 6.53](https://github.com/optpku/ReasBook/blob/v4.32.0/ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Incoming/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Chap06/Definition_6_53.lean)
* [Definition 6.54](https://github.com/optpku/ReasBook/blob/v4.32.0/ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Incoming/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Chap06/Definition_6_54.lean)
* [Proposition 6.42](https://github.com/optpku/ReasBook/blob/v4.32.0/ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Incoming/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Chap06/Proposition_6_42.lean)
* [Theorem 6.12](https://github.com/optpku/ReasBook/blob/v4.32.0/ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Incoming/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Chap06/Theorem_6_12.lean)
* [Theorem 6.13](https://github.com/optpku/ReasBook/blob/v4.32.0/ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Incoming/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Chap06/Theorem_6_13.lean)
* [Text 6.4.1-Total Variation as a First-Order Optimality Measure](https://github.com/optpku/ReasBook/blob/v4.32.0/ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Incoming/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Chap06/Text_6_4_1_Total_Variation_as_a_First_Order_Optimality_Measure.lean)
* [Example 6.4.1](https://github.com/optpku/ReasBook/blob/v4.32.0/ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Incoming/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Chap06/Example_6_4_1.lean)
* [Corollary 6.4.1](https://github.com/optpku/ReasBook/blob/v4.32.0/ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Incoming/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Chap06/Corollary_6_4_1.lean)
* [Text 6.4.2-Why Smoothness Is Needed](https://github.com/optpku/ReasBook/blob/v4.32.0/ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Incoming/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Chap06/Text_6_4_2_Why_Smoothness_Is_Needed.lean)
* [Definition 6.55](https://github.com/optpku/ReasBook/blob/v4.32.0/ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Incoming/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Chap06/Definition_6_55.lean)
* [Definition 6.56](https://github.com/optpku/ReasBook/blob/v4.32.0/ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Incoming/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Chap06/Definition_6_56.lean)
* [Lemma 6.16](https://github.com/optpku/ReasBook/blob/v4.32.0/ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Incoming/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Chap06/Lemma_6_16.lean)
* [Algorithm 6.5](https://github.com/optpku/ReasBook/blob/v4.32.0/ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Incoming/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Chap06/Algorithm_6_5.lean)
* [Definition 6.57](https://github.com/optpku/ReasBook/blob/v4.32.0/ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Incoming/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Chap06/Definition_6_57.lean)
* [Definition 6.58](https://github.com/optpku/ReasBook/blob/v4.32.0/ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Incoming/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Chap06/Definition_6_58.lean)
* [Definition 6.59](https://github.com/optpku/ReasBook/blob/v4.32.0/ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Incoming/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Chap06/Definition_6_59.lean)
* [Proposition 6.43](https://github.com/optpku/ReasBook/blob/v4.32.0/ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Incoming/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Chap06/Proposition_6_43.lean)
* [Theorem 6.14](https://github.com/optpku/ReasBook/blob/v4.32.0/ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Incoming/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Chap06/Theorem_6_14.lean)
* [Definition 6.60](https://github.com/optpku/ReasBook/blob/v4.32.0/ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Incoming/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Chap06/Definition_6_60.lean)
* [Proposition 6.44](https://github.com/optpku/ReasBook/blob/v4.32.0/ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Incoming/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Chap06/Proposition_6_44.lean)
* [Definition 6.61](https://github.com/optpku/ReasBook/blob/v4.32.0/ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Incoming/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Chap06/Definition_6_61.lean)
* [Definition 6.62](https://github.com/optpku/ReasBook/blob/v4.32.0/ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Incoming/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Chap06/Definition_6_62.lean)
* [Definition 6.63](https://github.com/optpku/ReasBook/blob/v4.32.0/ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Incoming/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Chap06/Definition_6_63.lean)
* [Lemma 6.17](https://github.com/optpku/ReasBook/blob/v4.32.0/ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Incoming/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Chap06/Lemma_6_17.lean)
* [Definition 6.64](https://github.com/optpku/ReasBook/blob/v4.32.0/ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Incoming/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Chap06/Definition_6_64.lean)
* [Proposition 6.45](https://github.com/optpku/ReasBook/blob/v4.32.0/ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Incoming/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Chap06/Proposition_6_45.lean)
* [Proposition 6.46](https://github.com/optpku/ReasBook/blob/v4.32.0/ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Incoming/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Chap06/Proposition_6_46.lean)
* [Proposition 6.47](https://github.com/optpku/ReasBook/blob/v4.32.0/ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Incoming/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Chap06/Proposition_6_47.lean)
* [Proposition 6.48](https://github.com/optpku/ReasBook/blob/v4.32.0/ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Incoming/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Chap06/Proposition_6_48.lean)
* [Text 6.4.4-Accuracy Certificates Recover Dual Information](https://github.com/optpku/ReasBook/blob/v4.32.0/ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Incoming/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Chap06/Text_6_4_4_Accuracy_Certificates_Recover_Dual_Information.lean)
* [Definition 6.65](https://github.com/optpku/ReasBook/blob/v4.32.0/ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Incoming/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Chap06/Definition_6_65.lean)
* [Proposition 6.49](https://github.com/optpku/ReasBook/blob/v4.32.0/ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Incoming/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Chap06/Proposition_6_49.lean)
* [Definition 6.66](https://github.com/optpku/ReasBook/blob/v4.32.0/ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Incoming/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Chap06/Definition_6_66.lean)
* [Theorem 6.15](https://github.com/optpku/ReasBook/blob/v4.32.0/ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Incoming/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Chap06/Theorem_6_15.lean)
* [Text 6.4.5-Strong Convexity Accelerates Conditional Gradients](https://github.com/optpku/ReasBook/blob/v4.32.0/ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Incoming/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Chap06/Text_6_4_5_Strong_Convexity_Accelerates_Conditional_Gradients.lean)
* [Algorithm 6.6](https://github.com/optpku/ReasBook/blob/v4.32.0/ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Incoming/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Chap06/Algorithm_6_6.lean)
* [Definition 6.67](https://github.com/optpku/ReasBook/blob/v4.32.0/ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Incoming/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Chap06/Definition_6_67.lean)
* [Proposition 6.50](https://github.com/optpku/ReasBook/blob/v4.32.0/ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Incoming/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Chap06/Proposition_6_50.lean)
* [Theorem 6.16](https://github.com/optpku/ReasBook/blob/v4.32.0/ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Incoming/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Chap06/Theorem_6_16.lean)
* [Text 6.4.6-Second-Order Model Applicability](https://github.com/optpku/ReasBook/blob/v4.32.0/ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Incoming/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Chap06/Text_6_4_6_Second_Order_Model_Applicability.lean)
-/
