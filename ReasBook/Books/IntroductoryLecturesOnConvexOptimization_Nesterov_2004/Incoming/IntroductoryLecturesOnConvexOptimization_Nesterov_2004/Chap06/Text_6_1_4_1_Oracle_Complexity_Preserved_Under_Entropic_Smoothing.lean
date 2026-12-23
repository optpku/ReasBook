/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Compat
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap01.Definition_1_2_12
import ReasLib.Optimization.Algorithms.OracleIteration
import ReasLib.Optimization.Problems.SimplexSaddlePoint.OracleWork

universe u v

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap06/Text_6_1_4_1_Oracle_Complexity_Preserved_Under_Entropic_Smoothing.lean
Text 6.1.4.1 — Oracle Complexity Preserved Under Entropic Smoothing.
If the original and entropy-smoothed simplex matrix-game schemes halt at exactly the same
oracle-call counts, every analytical-complexity witness for the original scheme is a witness
for the smoothed scheme. The companion checks compare the dense oracle arithmetic-work models
on `Δ[n] × Δ[m]` and lift the factor-eight bound to a single informational trajectory. -/
#check (_root_.GeneralIterativeScheme.isAnalyticalComplexity_of_haltsAt_iff :
  ∀ {Query : Type u} {Answer : Type v}
    {originalScheme smoothedScheme : GeneralIterativeScheme Query Answer} {N : ℕ},
    (∀ k, originalScheme.HaltsAt k ↔ smoothedScheme.HaltsAt k) →
    originalScheme.IsAnalyticalComplexity N → smoothedScheme.IsAnalyticalComplexity N)

#check (_root_.GeneralIterativeScheme.totalArithmeticWork_le_mul :
  ∀ {Query : Type u} {Answer : Type v} (scheme : GeneralIterativeScheme Query Answer)
    (originalOracleWork smoothedOracleWork : Query → Answer → ℕ)
    (originalMethodWork smoothedMethodWork : Set (Query × Answer) → ℕ) (C N : ℕ),
    (∀ k, scheme.iterationArithmeticWork smoothedOracleWork smoothedMethodWork k ≤
      C * scheme.iterationArithmeticWork originalOracleWork originalMethodWork k) →
    scheme.totalArithmeticWork smoothedOracleWork smoothedMethodWork N ≤
      C * scheme.totalArithmeticWork originalOracleWork originalMethodWork N)

#check (_root_.GeneralIterativeScheme.exists_isArithmeticalComplexity_le_mul :
  ∀ {Query : Type u} {Answer : Type v} (scheme : GeneralIterativeScheme Query Answer)
    (originalOracleWork smoothedOracleWork : Query → Answer → ℕ)
    (originalMethodWork smoothedMethodWork : Set (Query × Answer) → ℕ) {C M : ℕ},
    scheme.IsArithmeticalComplexity originalOracleWork originalMethodWork M →
    (∀ k, scheme.iterationArithmeticWork smoothedOracleWork smoothedMethodWork k ≤
      C * scheme.iterationArithmeticWork originalOracleWork originalMethodWork k) →
    ∃ M', scheme.IsArithmeticalComplexity smoothedOracleWork smoothedMethodWork M' ∧ M' ≤ C * M)

#check (_root_.SimplexSaddlePointProblem.denseOracleWork : ℕ+ → ℕ+ → ℕ)

#check (_root_.SimplexSaddlePointProblem.entropicDenseOracleWork : ℕ+ → ℕ+ → ℕ)

#check (_root_.SimplexSaddlePointProblem.entropicDenseOracleWork_le_eight_mul :
  ∀ n m : ℕ+, SimplexSaddlePointProblem.entropicDenseOracleWork n m ≤
    8 * SimplexSaddlePointProblem.denseOracleWork n m)

#check (_root_.SimplexSaddlePointProblem.entropicIterationWork_le_eight_mul :
  ∀ {Query : Type u} {Answer : Type v}
    (scheme : GeneralIterativeScheme Query Answer) (n m : ℕ+) (k : ℕ),
    scheme.iterationArithmeticWork (fun _ _ ↦ SimplexSaddlePointProblem.entropicDenseOracleWork n m)
        (fun _ ↦ 0) k ≤
      8 * scheme.iterationArithmeticWork (fun _ _ ↦ SimplexSaddlePointProblem.denseOracleWork n m)
        (fun _ ↦ 0) k)

#check (_root_.SimplexSaddlePointProblem.entropicTotalWork_le_eight_mul :
  ∀ {Query : Type u} {Answer : Type v}
    (scheme : GeneralIterativeScheme Query Answer) (n m : ℕ+) (N : ℕ),
    scheme.totalArithmeticWork (fun _ _ ↦ SimplexSaddlePointProblem.entropicDenseOracleWork n m)
        (fun _ ↦ 0) N ≤
      8 * scheme.totalArithmeticWork (fun _ _ ↦ SimplexSaddlePointProblem.denseOracleWork n m)
        (fun _ ↦ 0) N)

#check (_root_.SimplexSaddlePointProblem.exists_entropicArithmeticComplexity_le_eight_mul :
  ∀ {Query : Type u} {Answer : Type v}
    (scheme : GeneralIterativeScheme Query Answer) (n m : ℕ+) {M : ℕ},
    scheme.IsArithmeticalComplexity (fun _ _ ↦ SimplexSaddlePointProblem.denseOracleWork n m)
      (fun _ ↦ 0) M →
    ∃ M',
      scheme.IsArithmeticalComplexity (fun _ _ ↦ SimplexSaddlePointProblem.entropicDenseOracleWork n m)
        (fun _ ↦ 0) M' ∧
      M' ≤ 8 * M)
