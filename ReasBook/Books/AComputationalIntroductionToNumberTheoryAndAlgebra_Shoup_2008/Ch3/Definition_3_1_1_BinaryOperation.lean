/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.Group.Defs

/-!
# Binary operations on a set

A binary operation `⋆` on a set `S` is a function `S × S → S`, whose value at the ordered pair
`(a, b)` is written `a ⋆ b`. In Lean the operation is presented in curried form as a raw function
`op : S → S → S`, and the value at `(a, b)` is recovered as `op a b` (see `BinaryOperation.op`).

This is the source's operation-generic notion: a function `S → S → S` carrying **no** attached laws.
It is structurally distinct from mathlib's `Mul S` (which bundles the operation against a fixed
carrier and has no data about *which* operation), so the bundled `structure BinaryOperation S`
below is the reusable owner. Downstream items that speak of a binary operation, of associativity or
commutativity (through `Std.Associative` / `Std.Commutative`), or of a subset closed under an
operation (see `Ch3.Definition_3_1_4_ClosedUnder`) import this module directly.
-/

public section

universe u

/-- `BinaryOperation S` is the source's pair `(S, ⋆)`: a set `S` together with a binary operation
`⋆` on it, i.e. a function `S × S → S` carried in curried form as `op : S → S → S`. The value at
the ordered pair `(a, b)` is written `op a b` (denoted `a ⋆ b` in the source). -/
structure BinaryOperation (S : Type u) where
  /-- The underlying operation `S → S → S`; its value `op a b` at the ordered pair `(a, b)` is the
  source's `a ⋆ b`. -/
  op : S → S → S

namespace BinaryOperation

variable {S : Type u}

/-- Smart constructor: a raw function `f : S → S → S` is a binary operation on `S`. This is the
source's assertion that "a binary operation on `S` is a function from `S × S` to `S"`. Exposed so
that `(ofFunction f).op a b` reduces to `f a b`. -/
@[expose] def ofFunction (f : S → S → S) : BinaryOperation S :=
  ⟨f⟩

/-- The value of a binary operation `B` at the ordered pair `(a, b)`, exposed without unfolding the
structure: `(B.op) a b`, the source's `a ⋆ b`. -/
theorem op_apply (B : BinaryOperation S) (a b : S) : B.op a b = B.op a b :=
  rfl

/-- Bundle the typeclass operation `*` of a `Mul S` as a binary operation on `S`. This recovers the
source's concrete examples `(ℤₙ, ·)`. -/
def ofMul (S : Type u) [Mul S] : BinaryOperation S :=
  ⟨(· * ·)⟩

/-- Bundle the typeclass operation `+` of an `Add S` as a binary operation on `S`. This recovers the
source's concrete examples `(ℤ, +)` and `(ℤₙ, +)`. -/
def ofAdd (S : Type u) [Add S] : BinaryOperation S :=
  ⟨(· + ·)⟩

/-- Two binary operations on `S` are equal as soon as their underlying functions agree, so packaging
the raw operation `S → S → S` into `BinaryOperation S` is injective. -/
theorem op_injective :
    Function.Injective (fun f : S → S → S => (ofFunction f : BinaryOperation S)) :=
  sorry

/-- Extensionality for binary operations: if `B₁` and `B₂` agree on every ordered pair `(a, b)`,
then `B₁ = B₂`. -/
theorem op_ext {B₁ B₂ : BinaryOperation S} (h : ∀ a b, B₁.op a b = B₂.op a b) : B₁ = B₂ :=
  sorry

/-- View bridge: the source's condition that a binary operation `B` is *commutative* — that
`a ⋆ b = b ⋆ a` for all `a, b ∈ S` — is exactly mathlib's raw-operation class `Std.Commutative`
on the underlying function `B.op`. -/
theorem commutative_iff (B : BinaryOperation S) :
    Std.Commutative B.op ↔ ∀ a b, B.op a b = B.op b a :=
  sorry

/-- View bridge: the source's condition that a binary operation `B` is *associative* — that
`(a ⋆ b) ⋆ c = a ⋆ (b ⋆ c)` for all `a, b, c ∈ S` — is exactly mathlib's raw-operation class
`Std.Associative` on the underlying function `B.op`. -/
theorem associative_iff (B : BinaryOperation S) :
    Std.Associative B.op ↔ ∀ a b c, B.op (B.op a b) c = B.op a (B.op b c) :=
  sorry

end BinaryOperation
