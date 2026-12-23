/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Compat

import ReasLib.Algebra.Group.RepeatedSquaring

universe u

/- The repeated-squaring recursion starts at `(X₀, Y₀) = (A, 1)` and updates
`X_{i+1} = X_i^2`, `Y_{i+1} = Y_i X_i`. At stage `k`, it outputs
`(A^(2^k), A^(2^k - 1))`; equivalently, for `p = 2^k`, it outputs
`A^p` and `A^(p - 1)`. -/

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap07/Algorithm_7_11.lean
Algorithm 7.11: the repeated-squaring recursion and its joint output formula. -/
#check (_root_.repeatedSquaring_eq_powers :
  ∀ {α : Type u} [Monoid α] (A : α) (k : ℕ),
    repeatedSquaring A k = (A ^ (2 ^ k), A ^ (2 ^ k - 1)))

#check (_root_.repeatedSquaring : ∀ {α : Type u} [Monoid α], α → ℕ → α × α)

-- The named first and second outputs of the repeated-squaring recursion.
#check (_root_.repeatedSquaringX : ∀ {α : Type u} [Monoid α], α → ℕ → α)
#check (_root_.repeatedSquaringY : ∀ {α : Type u} [Monoid α], α → ℕ → α)

-- The coordinate formulas follow by projecting the joint output formula.
#check (_root_.repeatedSquaringX_eq_pow :
  ∀ {α : Type u} [Monoid α] (A : α) (k : ℕ), repeatedSquaringX A k = A ^ (2 ^ k))
#check (_root_.repeatedSquaringY_eq_pow_pred :
  ∀ {α : Type u} [Monoid α] (A : α) (k : ℕ),
    repeatedSquaringY A k = A ^ (2 ^ k - 1))
