/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch11.Remark_11_6_5

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch11.Remark_11_6_6_Reducibility
public import Mathlib.Computability.Reduce
public import Mathlib.Computability.TuringMachine.Computable

/-!
# Remark 11.6.6: deterministic poly-time reducibility and equivalence

This file is the source-facing entry for the paragraph preceding Exercise 11.10 in §11.3 of the
source. The source introduces two complexity-theoretic notions between computational problems:

See Shoup, *A Computational Introduction to Number Theory and Algebra* (2008), PDF p. 354.





The reusable owner of both notions — the reduction witness `Ch11.Reduction` with its solver,
step count, and polynomial overhead bound, the two relations, and their `refl`/`trans`/`Equivalence`
companions — lives in the directly importable sibling `Ch11.Remark_11_6_6_Reducibility`. The
declarations below are the labelled, source-facing surface: the two predicates with the source label
preserved verbatim in their docstrings.

The `#check`s at the end record the canonical mathlib anchors the new owner refines: the poly-time
*function* layer `Turing.TM2ComputableInPolyTime` (whose polynomial-time witness is a `Polynomial ℕ`
bound on a machine's step count), and the reduction/equivalence *shape* of `ManyOneReducible` and
`ManyOneEquiv` — each one a computable, non-oracle, non-polynomial analogue of the source's notions.

Everything here is a statement; the target introduces no proofs. -/

public section

namespace Ch11

/-- Remark 11.6.6 (1): the source's first notion. Problem `A` is *deterministic poly-time reducible*
to problem `B` if there exists a deterministic algorithm `R` for solving `A` that makes calls to a
subroutine for `B`, where the running time of `R` (not including the running time for the subroutine
for `B`) is polynomial in the input length. A problem is a `Prop`-valued decision predicate `A` on
an instance type together with an input-length function `len`; the witness is a
`Ch11.Reduction A B len` carrying the deterministic solver, its correctness against a correct
subroutine oracle for `B`, and the polynomial bound on `R`'s own running time. -/
def deterministicPolyTimeReducible {α : Type u} {β : Type v} (A : α → Prop) (B : β → Prop)
    (len : α → ℕ) : Prop :=
  Ch11.DeterministicPolyTimeReducible A B len

/-- See Shoup, *A Computational Introduction to Number Theory and Algebra* (2008), PDF p. 354.



 -/
def deterministicPolyTimeEquivalent {α : Type u} {β : Type v} (A : α → Prop) (B : β → Prop)
    (lenA : α → ℕ) (lenB : β → ℕ) : Prop :=
  Ch11.DeterministicPolyTimeEquivalent A B lenA lenB

/-- Bridge: the source-facing `deterministicPolyTimeReducible` is the reusable owner
`Ch11.DeterministicPolyTimeReducible`, so downstream users may rewrite between the two names. -/
theorem deterministicPolyTimeReducible_eq {α : Type u} {β : Type v} (A : α → Prop) (B : β → Prop)
    (len : α → ℕ) :
    deterministicPolyTimeReducible A B len = Ch11.DeterministicPolyTimeReducible A B len :=
  sorry

/-- Bridge: the source-facing `deterministicPolyTimeEquivalent` is the reusable owner
`Ch11.DeterministicPolyTimeEquivalent`, exposing the conjunction to the two reduction directions. -/
theorem deterministicPolyTimeEquivalent_def {α : Type u} {β : Type v} (A : α → Prop) (B : β → Prop)
    (lenA : α → ℕ) (lenB : β → ℕ) :
    deterministicPolyTimeEquivalent A B lenA lenB ↔
      Ch11.DeterministicPolyTimeReducible A B lenA ∧
        Ch11.DeterministicPolyTimeReducible B A lenB :=
  sorry

-- Canonical mathlib anchors refined by this item's new owner: the poly-time *function* layer and
-- the reduction/equivalence *shape* (non-poly, many-one) analogues.
#check Turing.TM2ComputableInPolyTime
#check Turing.TM2ComputableInPolyTime.toTM2ComputableInTime
#check ManyOneReducible
#check ManyOneEquiv

end Ch11

end

@[expose] public section
namespace AntStatements.Ch11
def SourceDeterministicPolyEquivalent (A B : List ℤ → List ℤ → Prop) : Prop :=
  SourceDeterministicPolyReducible A B ∧ SourceDeterministicPolyReducible B A
end AntStatements.Ch11
end
