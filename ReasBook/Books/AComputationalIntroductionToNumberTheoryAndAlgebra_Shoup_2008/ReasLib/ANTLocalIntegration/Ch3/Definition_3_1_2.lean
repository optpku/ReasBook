/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch3.Definition_3_1_1_BinaryOperation
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch3.Definition_3_1_2_Nary

/-!
# Definition 3.1.2 — Associative binary operations

Source item **Definition 3.1.2**: a binary operation `⋆` on `S` is *associative* if
`(a ⋆ b) ⋆ c = a ⋆ (b ⋆ c)` for all `a, b, c ∈ S`; in that case `a ⋆ b ⋆ c`, and more generally
`a₁ ⋆ ⋯ ⋆ aₙ` for `n ≥ 2`, may be written without any ambiguity.

This file is the thin source-facing entry. The associativity *condition* for a raw operation is
already owned by mathlib (`Std.Associative`) together with the project bridge
`BinaryOperation.associative_iff` from `Definition 3.1.1`, so that clause is a labeled canonical
reuse rather than a new owner. The genuinely new content — the unambiguous `n`-ary product — is
owned by the sibling module `Ch3/Definition_3_1_2_Nary.lean`, which is imported here.
-/

@[expose] public section

universe u

namespace Definition_3_1_2

variable {S : Type u}

/-- **Definition 3.1.2 (1)**. A binary operation `B : BinaryOperation S` is *associative* when
`(a ⋆ b) ⋆ c = a ⋆ (b ⋆ c)` for all `a, b, c ∈ S`, i.e. exactly when `Std.Associative B.op` holds
(see `BinaryOperation.associative_iff`). This is the source's first sentence, kept as source-facing
*reuse*: the associativity condition is owned canonically by `Std.Associative` and introduces no new
owner. -/
abbrev associativeStar (B : BinaryOperation S) : Prop := Std.Associative B.op

/-- **Definition 3.1.2 (2)**. More generally, for `a₁, …, aₙ ∈ S` with `n ≥ 2` the product
`a₁ ⋆ ⋯ ⋆ aₙ` may be written without any ambiguity. This is the source-facing spelling of the
`n`-ary product `a₁ ⋆ ⋯ ⋆ aₙ` for the factor family `a : Fin (n + 1) → S`: it is the
operation-generic product owned by `BinaryOperation.nary` in the sibling module, whose
parenthesization-independence theorem `BinaryOperation.nary_parenthesization_independent` is the
formal content of the source's unambiguity claim. -/
abbrev naryStar (B : BinaryOperation S) (n : Nat) (a : Fin (n + 1) → S) : S :=
  BinaryOperation.nary B n a

/-- The `n`-ary product of a two-element family is the binary operation `a ⋆ b`, the base case
`n = 2` of `a₁ ⋆ ⋯ ⋆ aₙ`. -/
theorem naryStar_pair (B : BinaryOperation S) (a b : S) :
    naryStar B 1 (fun i : Fin 2 ↦ if (i : Nat) = 0 then a else b) = B.op a b :=
  sorry

end Definition_3_1_2

-- Canonical reuse block for `Definition 3.1.2`:
-- the associativity condition (first sentence) is mathlib's `Std.Associative` with the project
-- bridge from `Definition 3.1.1`, and the unambiguity of `a₁ ⋆ ⋯ ⋆ aₙ` (final sentence) is the
-- `n`-ary product owner together with its parenthesization-independence theorem.
#check @BinaryOperation.associative_iff
#check @BinaryOperation.nary
#check @BinaryOperation.nary_parenthesization_independent
