/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import Mathlib.Analysis.InnerProductSpace.PiL2
import ReasLib.Order.Minimizer

variable {n : ℕ}

/- Chapter01 Definition 1.4.2 (1): the canonical owner for an unconstrained global minimizer of
`f : EuclideanSpace ℝ (Fin n) → ℝ` at `xStar` is `IsMinOn f Set.univ xStar`.
Mathlib's `isMinOn_univ_iff` gives the exact pointwise characterization.
-/
#check (_root_.IsMinOn :
  (EuclideanSpace ℝ (Fin n) → ℝ) → Set (EuclideanSpace ℝ (Fin n)) →
    EuclideanSpace ℝ (Fin n) → Prop)
#check (_root_.isMinOn_univ_iff :
  ∀ {f : EuclideanSpace ℝ (Fin n) → ℝ} {a : EuclideanSpace ℝ (Fin n)},
    IsMinOn f Set.univ a ↔ ∀ x, f a ≤ f x)

variable {α : Type*} {β : Type*} [Preorder β]

/-
Chapter01 Definition 1.4.2 (2): `IsStrictMinOn f s a` expresses strict minimization on a set.
The unconstrained strict global notion specializes the feasible set to `Set.univ`.
-/
#check (_root_.IsStrictMinOn : (α → β) → Set α → α → Prop)
#check (_root_.isStrictMinOn_iff :
  ∀ (f : α → β) (s : Set α) (a : α),
    IsStrictMinOn f s a ↔ a ∈ s ∧ ∀ x : α, x ∈ s → x ≠ a → f a < f x)
#check (_root_.IsStrictMinOn.isMinOn :
  ∀ {f : α → β} {s : Set α} {a : α}, IsStrictMinOn f s a → IsMinOn f s a)

/- OptimizationTheoryAndMethods_SunYuan_2006:Chap01/Definition_1_4_2.lean
The strict global minimum condition compares the candidate with every distinct point. -/
#check (_root_.isStrictMinOn_univ_iff :
  ∀ (f : α → β) (a : α), IsStrictMinOn f Set.univ a ↔ ∀ x : α, x ≠ a → f a < f x)
