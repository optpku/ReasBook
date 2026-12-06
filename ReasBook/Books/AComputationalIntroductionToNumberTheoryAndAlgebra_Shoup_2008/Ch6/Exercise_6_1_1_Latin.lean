/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.Group.Defs
public import Mathlib.Logic.Function.Basic

/-!
# Latin operation tables

Shoup, Exercise 6.1(b): the group operation table of every finite abelian group is a Latin square,
i.e. each element of the group appears exactly once in each row and column.

This module owns the reusable, group-independent predicate `Ch6.IsLatinAddTable` on a binary
operation of any type, together with its unique-occurrence API and the cancellative-group bridge.
-/

public section

universe u

namespace Ch6

/-- A binary operation `Add` on `G` has a Latin operation table when every row map
`x ↦ Add a x` and every column map `x ↦ Add x b` is a bijection of `G`. For finite `G` this says
that each entry occurs exactly once in each row and each column. -/
def IsLatinAddTable {G : Type u} (Add : G → G → G) : Prop :=
  (∀ a : G, Function.Bijective (fun x : G ↦ Add a x)) ∧
    (∀ b : G, Function.Bijective (fun x : G ↦ Add x b))

/-- A Latin operation table is exactly an operation for which every row equation `Add a x = c` and
every column equation `Add x b = c` has a unique solution. -/
theorem IsLatinAddTable_iff {G : Type u} (Add : G → G → G) :
    IsLatinAddTable Add ↔
      (∀ a c : G, ∃! x : G, Add a x = c) ∧ (∀ b c : G, ∃! x : G, Add x b = c) :=
  sorry

/-- In a Latin operation table, every element `c` appears exactly once in the row indexed by `a`. -/
theorem row_unique {G : Type u} (Add : G → G → G) (h : IsLatinAddTable Add) (a c : G) :
    ∃! x : G, Add a x = c :=
  sorry

/-- In a Latin operation table, every element `c` appears exactly once in the column indexed by
`b`. -/
theorem col_unique {G : Type u} (Add : G → G → G) (h : IsLatinAddTable Add) (b c : G) :
    ∃! x : G, Add x b = c :=
  sorry

/-- In an additive cancellative monoid, the row equation `a + x = c` has a unique solution whenever
it has a solution; surjectivity is not claimed because additive inverses need not exist. -/
theorem addCancelMonoid_row_unique_of_exists {G : Type u} [AddCancelMonoid G] (a c : G) :
    (∃ x : G, a + x = c) → ∃! x : G, a + x = c :=
  sorry

/-- In an additive cancellative monoid, the column equation `x + b = c` has a unique solution
whenever it has a solution. -/
theorem addCancelMonoid_col_unique_of_exists {G : Type u} [AddCancelMonoid G] (b c : G) :
    (∃ x : G, x + b = c) → ∃! x : G, x + b = c :=
  sorry

end Ch6
