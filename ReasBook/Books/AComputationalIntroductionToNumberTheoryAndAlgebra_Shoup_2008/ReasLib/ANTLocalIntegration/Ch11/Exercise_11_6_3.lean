/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch11.Remark_11_6_6_Reducibility
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch11.Remark_11_6_6
public import Mathlib.Computability.Reduce

/-!
# Exercise 11.6.3: the complexity-theoretic notions of §11.3

This file is the source-facing entry for the lead-in sentence of §11.3 of the source, immediately
before Exercises 11.6.6/11.6.7 on the Diffie–Hellman key establishment protocol:

> For the following exercise, we need the following notions from complexity theory.

The notions alluded to are the two bullet definitions that follow in the source: problem `A` is
*deterministic poly-time reducible* to problem `B`, and problems `A` and `B` are *deterministic
poly-time equivalent*. Both notions are already owned by the directly importable foundation module
`Ch11.Remark_11_6_6_Reducibility`:

* the data-bearing reduction witness `Ch11.Reduction A B len` (the deterministic algorithm `R`,
  stored as a solver against a `B`-subroutine oracle, together with its own step count and a
  polynomial overhead bound excluding the subroutine's time);
* the `Prop`-valued relation `Ch11.DeterministicPolyTimeReducible A B len`;
* the `Prop`-valued relation `Ch11.DeterministicPolyTimeEquivalent A B lenA lenB`, the conjunction
  of the two reduction directions.

This item introduces no new owner. It recovers the source sentence as thin labeled `Prop`-valued
bridges to the existing owners, an unfolding companion for the equivalence clause, and a canonical
`#check` block naming the owner and its companion API. A problem is a `Prop`-valued decision
predicate on an instance type together with its input-length function `len`, matching the source's
"polynomial in the input length".
-/

public section

namespace Ch11

universe u v

/-- Exercise 11.6.3 (1): problem `A` is *deterministic poly-time reducible* to problem `B` if there
exists a deterministic algorithm `R` for solving `A` that makes calls to a subroutine for `B`, where
the running time of `R` (not including the running time for the subroutine for `B`) is polynomial in
the input length. `A` and `B` are the source's problems, given as decision predicates on their
instance types, and `len : α → ℕ` is the source's input length; the relation is the chapter owner
`Ch11.DeterministicPolyTimeReducible`, whose witness is a concrete `Ch11.Reduction`. -/
def exercise_11_6_3_deterministicPolyTimeReducible {α : Type u} {β : Type v} (A : α → Prop)
    (B : β → Prop) (len : α → ℕ) : Prop :=
  DeterministicPolyTimeReducible A B len

/-- See Shoup, *A Computational Introduction to Number Theory and Algebra* (2008), PDF p. 354. Lean references include `Ch11.DeterministicPolyTimeEquivalent`.


 -/
def exercise_11_6_3_deterministicPolyTimeEquivalent {α : Type u} {β : Type v} (A : α → Prop)
    (B : β → Prop) (lenA : α → ℕ) (lenB : β → ℕ) : Prop :=
  DeterministicPolyTimeEquivalent A B lenA lenB

/-- Exercise 11.6.3 (2): unfolding of the equivalence clause into the source's literal reading — `A`
is deterministic poly-time reducible to `B` *and* `B` is deterministic poly-time reducible to `A`,
each direction carrying its own input-length function. Both directions are exposed so downstream
users may consume one of them alone. -/
theorem exercise_11_6_3_deterministicPolyTimeEquivalent_iff {α : Type u} {β : Type v}
    (A : α → Prop) (B : β → Prop) (lenA : α → ℕ) (lenB : β → ℕ) :
    exercise_11_6_3_deterministicPolyTimeEquivalent A B lenA lenB ↔
      DeterministicPolyTimeReducible A B lenA ∧ DeterministicPolyTimeReducible B A lenB :=
  sorry

-- Canonical reusable API of the chapter owners for the two source notions.
#check @Ch11.Reduction
#check @Ch11.Reduction.ofSolver
#check @Ch11.Reduction.toReducible
#check @Ch11.DeterministicPolyTimeReducible
#check @Ch11.deterministicPolyTimeReducible_iff
#check @Ch11.DeterministicPolyTimeEquivalent
#check @Ch11.deterministicPolyTimeEquivalent_iff
#check @Ch11.equivalence_deterministicPolyTimeEquivalent
#check @Ch3.IsPolynomialTime
#check @ManyOneReducible

end Ch11

end

#check AntStatements.Ch11.SourceDeterministicPolyReducible
#check AntStatements.Ch11.SourceDeterministicPolyEquivalent
