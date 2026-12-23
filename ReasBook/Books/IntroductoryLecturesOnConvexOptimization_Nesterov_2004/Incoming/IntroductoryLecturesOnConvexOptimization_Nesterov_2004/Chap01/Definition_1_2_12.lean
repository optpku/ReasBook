/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap01.Definition_1_2_11
import ReasLib.Optimization.Algorithms.OracleIteration

universe u v

#check (_root_.GeneralIterativeScheme.iterationArithmeticWork :
  ∀ {Query : Type u} {Answer : Type v},
    GeneralIterativeScheme Query Answer → (Query → Answer → ℕ) →
      (Set (Query × Answer) → ℕ) → ℕ → ℕ)

#check (_root_.GeneralIterativeScheme.totalArithmeticWork :
  ∀ {Query : Type u} {Answer : Type v},
    GeneralIterativeScheme Query Answer → (Query → Answer → ℕ) →
      (Set (Query × Answer) → ℕ) → ℕ → ℕ)

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap01/Definition_1_2_12.lean
For an information-set-based black-box iterative scheme, the arithmetical complexity counts the
arithmetic operations performed by the oracle and the method up to the analytical complexity
threshold for the chosen stopping criterion. At each iteration the oracle cost is evaluated at the
current query and reply, and the method cost is evaluated at the updated informational set. -/
#check (_root_.GeneralIterativeScheme.IsArithmeticalComplexity :
  ∀ {Query : Type u} {Answer : Type v},
    GeneralIterativeScheme Query Answer → (Query → Answer → ℕ) →
      (Set (Query × Answer) → ℕ) → ℕ → Prop)

#check (_root_.GeneralIterativeScheme.isArithmeticalComplexity_iff :
  ∀ {Query : Type u} {Answer : Type v} {scheme : GeneralIterativeScheme Query Answer}
    {oracleWork : Query → Answer → ℕ} {methodWork : Set (Query × Answer) → ℕ} {M : ℕ},
      scheme.IsArithmeticalComplexity oracleWork methodWork M ↔
        ∃ N : ℕ, scheme.IsAnalyticalComplexity N ∧
          M = scheme.totalArithmeticWork oracleWork methodWork N)

#check (_root_.GeneralIterativeScheme.isArithmeticalComplexity_iff_haltsAt :
  ∀ {Query : Type u} {Answer : Type v} {scheme : GeneralIterativeScheme Query Answer}
    {oracleWork : Query → Answer → ℕ} {methodWork : Set (Query × Answer) → ℕ} {M : ℕ},
      scheme.IsArithmeticalComplexity oracleWork methodWork M ↔
        ∃ N : ℕ, scheme.HaltsAt N ∧ (∀ m < N, ¬ scheme.HaltsAt m) ∧
          M = scheme.totalArithmeticWork oracleWork methodWork N)
