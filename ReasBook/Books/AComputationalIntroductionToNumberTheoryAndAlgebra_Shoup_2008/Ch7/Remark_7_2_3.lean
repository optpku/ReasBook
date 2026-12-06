/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.Data.ZMod.Basic
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# The residue rings `ZMod p` are finite fields of cardinality `p`

Shoup §7.1.2: for every prime `p`, the residue ring `ℤ_p` is a finite field of
cardinality `p`. Here `ℤ_p` is mathlib's `ZMod p`, and all three claims are canonical mathlib API:
the `Field` instance is provided under `[Fact (Nat.Prime p)]`, `ZMod p` is a `Fintype`, and
`Nat.card (ZMod p) = p` for every `p`.

The remark also forward-references fields of cardinality `p ^ w` (Chapter 19) and specific fields of
cardinality `p ^ 2` (Examples 7.40, 7.59, 7.60); those are later items and are not encoded here.
-/

/- Remark 7.2.3: for every prime `p`, `ZMod p` is a field, is finite, and has cardinality `p`. -/
#check (fun (p : ℕ) [Fact (Nat.Prime p)] => (inferInstance : Field (ZMod p)))
#check (fun (p : ℕ) [Fact (Nat.Prime p)] => (inferInstance : Fintype (ZMod p)))
#check (fun (p : ℕ) [Fact (Nat.Prime p)] =>
  Nat.card_zmod p : ∀ (p : ℕ) [Fact (Nat.Prime p)], Nat.card (ZMod p) = p)

#check @GaloisField.card
