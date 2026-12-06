/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch3.Definition_3_1_1_BinaryOperation

/-!
# Definition 3.1.1: binary operations

The source defines the following notion. A binary operation `⋆` on a set `S` is a function from
`S × S` to `S`, where the value of the function at `(a, b) ∈ S × S` is denoted `a ⋆ b`.

The reusable foundation of this vocabulary is `Ch3.Definition_3_1_1_BinaryOperation`: the bundled
owner `BinaryOperation S`, carried in curried form as `op : S → S → S`, whose value at the ordered
pair `(a, b)` is `op a b` (the source's `a ⋆ b`). The target re-exposes the labeled source-facing
`binaryOperationDef` as an alias of the smart constructor `BinaryOperation.ofFunction`, and records
the surrounding prose (the source calls such an operation *associative* / *commutative* when the
stated identities hold) through the bridge lemmas `BinaryOperation.associative_iff` and
`BinaryOperation.commutative_iff`, which identify those conditions with mathlib's raw-operation
classes `Std.Associative` and `Std.Commutative`.
-/

public section

/-- Definition 3.1.1: a binary operation `⋆` on a set `S` is a function from `S × S` to `S`, where
the value of the function at `(a, b) ∈ S × S` is denoted `a ⋆ b`. Formally this is the bundled
owner `BinaryOperation S`, whose underlying operation is a raw curried function `f : S → S → S`,
with value `(binaryOperationDef f).op a b = f a b`. -/
abbrev binaryOperationDef {S : Type u} (f : S → S → S) : BinaryOperation S :=
  BinaryOperation.ofFunction f

/-- The labeled source-facing operation evaluates as expected: `(binaryOperationDef f).op a b` is
the source's `a ⋆ b`, i.e. the value of the function at the ordered pair `(a, b)`. -/
theorem binaryOperationDef_apply {S : Type u} (f : S → S → S) (a b : S) :
    (binaryOperationDef f).op a b = f a b :=
  rfl

end
