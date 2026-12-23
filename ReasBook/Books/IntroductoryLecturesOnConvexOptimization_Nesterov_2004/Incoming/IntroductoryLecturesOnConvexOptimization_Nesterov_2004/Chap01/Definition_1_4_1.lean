/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Compat
import ReasLib.Order.Monotone

/- Definition 1.4.1 is a source-facing recall in the order-theoretic monotonicity domain.

Layer targeted by this refinement:
* source-facing recall of the core/canonical owner predicate `Antitone`

Sampled owner-style declarations:
* `Antitone`, the owner notion of a decreasing sequence on a preorder
* `antitone_nat_of_succ_le`, the canonical `ℕ` constructor from the one-step decrease condition

Primitive data:
* the antitonicity condition `Antitone a`

Derived API:
* the textbook successor-step criterion `∀ k, a (k + 1) ≤ a k`, obtained by evaluating
  `Antitone a` on `Nat.le_succ` and conversely rebuilding `Antitone a` with
  `antitone_nat_of_succ_le`

This file therefore introduces no parallel wrapper API for relaxation sequences.
-/

universe u

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap01/Definition_1_4_1.lean -/
#check (_root_.antitone_nat_iff_succ_le :
  ∀ {α : Type u} [Preorder α] {f : ℕ → α}, Antitone f ↔ ∀ n : ℕ, f (n + 1) ≤ f n)

#check (Antitone : (ℕ → ℝ) → Prop)
#check (_root_.antitone_nat_of_succ_le :
  ∀ {α : Type u} [Preorder α] {f : ℕ → α}, (∀ n : ℕ, f (n + 1) ≤ f n) → Antitone f)
