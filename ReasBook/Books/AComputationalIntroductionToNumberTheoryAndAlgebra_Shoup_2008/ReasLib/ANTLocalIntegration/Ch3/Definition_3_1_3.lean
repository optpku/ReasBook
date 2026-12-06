/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch3.Definition_3_1_1_BinaryOperation
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch3.Definition_3_1_1
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch3.Definition_3_1_2_Nary

/-!
# Definition 3.1.3 — Commutative binary operations and reordering

Source item **Definition 3.1.3**: a binary operation `⋆` on `S` is called *commutative* if
`a ⋆ b = b ⋆ a` for all `a, b ∈ S`. If moreover `⋆` is both associative and commutative, then the
expression `a₁ ⋆ ⋯ ⋆ aₙ` is not only unambiguous but its value is unchanged under any re-ordering
of the factors `aᵢ`.

This file is the thin source-facing entry and introduces no new owner. The commutativity
*condition* is mathlib's raw-operation class `Std.Commutative` together with the project bridge
`BinaryOperation.commutative_iff` from `Definition 3.1.1`; the re-ordering claim is the
operation-generic permutation invariance of the `n`-ary product, owned by
`BinaryOperation.nary_perm` in the sibling module `Ch3/Definition_3_1_2_Nary.lean`. The word
"unambiguous" is associativity alone, already owned there by
`BinaryOperation.nary_parenthesization_independent`.
-/

public section

universe u

namespace Ch3

variable {S : Type u}

/-- Definition 3.1.3 (1): a binary operation `B` on `S` is *commutative* — `a ⋆ b = b ⋆ a` for all
`a, b ∈ S` — exactly when `Std.Commutative B.op` holds. This is the source-facing spelling of the
first sentence, bridged to the canonical condition by `BinaryOperation.commutative_iff`. -/
theorem binaryOperation_commutative (B : BinaryOperation S) :
    Std.Commutative B.op ↔ ∀ a b : S, B.op a b = B.op b a :=
  BinaryOperation.commutative_iff B

/-- Definition 3.1.3 (2): if a binary operation `B` on `S` is both associative and commutative,
then its `n`-ary product `a₁ ⋆ ⋯ ⋆ aₙ` is unchanged under any re-ordering `σ` of the factors, i.e.
`BinaryOperation.nary B n (fun i ↦ a (σ i)) = BinaryOperation.nary B n a`. This is the re-ordering
half of the source's second sentence, bridged to `BinaryOperation.nary_perm`. -/
theorem binaryOperation_nary_commutative_perm (B : BinaryOperation S)
    (h : Std.Associative B.op) (hc : Std.Commutative B.op) (n : Nat)
    (a : Fin (n + 1) → S) (σ : Equiv.Perm (Fin (n + 1))) :
    BinaryOperation.nary B n (fun i ↦ a (σ i)) = BinaryOperation.nary B n a :=
  BinaryOperation.nary_perm B h hc n a σ

end Ch3
