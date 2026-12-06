/-
Authors: Yankun Wang
-/

module

public import Mathlib.Data.Real.Basic

/-!
# Exercise 2.1.1

The relations `=`, `≤`, and `<` on `ℝ` are tested for the equivalence-relation
properties of Definition 2.1.1: reflexivity, symmetry and transitivity. Equality
is an equivalence relation; `≤` fails symmetry (hence is not an equivalence
relation); `<` fails both reflexivity and symmetry (hence is not an equivalence
relation).
-/

universe u

/-- Exercise 2.1.1 (1): the relation `=` on `ℝ` is an equivalence relation, since it is
reflexive, symmetric and transitive. -/
public theorem exercise2_1_1_eq : Equivalence (· = · : ℝ → ℝ → Prop) := sorry

/-- Exercise 2.1.1 (2): the relation `≤` on `ℝ` is not symmetric, and hence is not an
equivalence relation. -/
public theorem exercise2_1_1_le : ¬ Equivalence (· ≤ · : ℝ → ℝ → Prop) := sorry

/-- Exercise 2.1.1 (3): the relation `<` on `ℝ` is not reflexive, and hence is not an
equivalence relation. -/
public theorem exercise2_1_1_lt : ¬ Equivalence (· < · : ℝ → ℝ → Prop) := sorry

/-- The relation `≤` fails symmetry, independently of transitivity: on `ℝ` there are
`a b` with `a ≤ b` but not `b ≤ a`. -/
public theorem exercise2_1_1_le_symm_fails : ¬ ∀ a b : ℝ, a ≤ b → b ≤ a := sorry

/-- The relation `<` fails reflexivity: some real number is not strictly less than
itself. -/
public theorem exercise2_1_1_lt_refl_fails : ¬ ∀ a : ℝ, a < a := sorry

/-- The relation `<` fails symmetry independently of reflexivity: some `a < b` does
not satisfy `b < a`. -/
public theorem exercise2_1_1_lt_symm_fails : ¬ ∀ a b : ℝ, a < b → b < a := sorry

/-- In a linear order `α`, the relation `≤` is an equivalence relation exactly when
both directions of `≤` always hold, i.e. the order is trivial; this isolates the
antisymmetry obstruction behind Exercise 2.1.1 (2). -/
public theorem exercise2_1_1_ordering_iff {α : Type u} [LinearOrder α] :
    Equivalence (· ≤ · : α → α → Prop) ↔ ∀ a b : α, a ≤ b → b ≤ a := sorry
