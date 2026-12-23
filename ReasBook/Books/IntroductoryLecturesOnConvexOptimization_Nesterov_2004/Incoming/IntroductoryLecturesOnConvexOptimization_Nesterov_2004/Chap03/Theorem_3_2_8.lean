/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/


import Mathlib.Tactic.Recall
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap03.Theorem_3_50

/-! # Theorem 3.2.8, p. 217
The exact-value model uses the Chapter 1 ordered transcript.
The budget inequality gives a hard instance at every finite horizon.
The second bound uses a logarithm to base five for arbitrary accuracy.
The third declaration gives the natural logarithm asserted in the text
when the logarithm is at most four or the query count is below `4n`.
The full range of accuracies is proved in dimension one by the two-query
construction and in dimensions at least 33 by the orthogonal construction.
The common entry also covers fewer than 0.42 n² queries. An explicit integer
threshold strengthens this in dimensions 2 through 32. In particular, at
exactly four queries per dimension, a deferred final choice forces MR ≤ 425ε. -/

recall deterministic_value_oracle_query_budget
recall value_oracle_query_bounds_asymmetric
recall value_oracle_query_lower_bound_of_uniform_epsilon_guarantee

recall deterministic_value_oracle_scalar_budget
recall deterministic_value_oracle_scalar_log
recall value_oracle_query_lower_bound_one_dimension

recall deterministic_value_oracle_orthogonal_budget
recall deterministic_value_oracle_recovery_budget
recall deterministic_value_oracle_center_budget
recall deterministic_value_oracle_large_dimension
recall value_oracle_query_lower_bound_large_dimension
recall deterministic_value_oracle_quadratic
recall value_oracle_query_lower_bound_covered

recall deterministic_value_oracle_center_budget_refined
recall center_limit_table
recall value_oracle_query_lower_bound_center_limit
recall value_oracle_query_lower_bound_center_covered

recall deterministic_value_oracle_four_budget
recall value_oracle_query_lower_bound_deferred
recall value_oracle_threshold_table
recall value_oracle_query_lower_bound_range
