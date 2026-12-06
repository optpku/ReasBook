/-
Authors: Yankun Wang
-/

module

public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.FieldTheory.Cardinality
public import Mathlib.Data.ZMod.Defs

/-!
# Exercise 19.2.1: finite fields of every prime-power cardinality

Section 19.2 of the source opens with the goal

> We want to show that there exist finite fields of every prime-power cardinality.

and then states the more general result it actually proves (`F` a finite field, `ℓ ≥ 1` an
integer, `E` an extension field of degree `ℓ` over `F`).

Mathlib already owns the sharp statement and its canonical witness: `GaloisField p w` is a
finite field of cardinality `p ^ w` (`GaloisField.card`), and the exact
"prime-power cardinality ↔ carries a finite field" characterization is
`Fintype.nonempty_field_iff` / `Field.nonempty_iff`. The declarations below are therefore
thin source-faithful bridges onto that vocabulary, with the prime case `w = 1` recovered by
`ZMod p` (`ZMod.card`).
-/

public section

universe u

namespace Ch19

/-- Exercise 19.2.1: for a prime `p` and an integer `w ≥ 1`, there exists a finite field of
cardinality `p ^ w`. The intended witness is mathlib's canonical construction
`GaloisField p w`, whose cardinality is `p ^ w` by `GaloisField.card`. -/
theorem exists_finiteField_card_primePow (p w : ℕ) [Fact p.Prime] (hw : w ≠ 0) :
    ∃ (α : Type u) (_ : Field α) (_ : Fintype α), Fintype.card α = p ^ w := sorry

/-- Exercise 19.2.1, companion characterization: a natural number `n` is a prime power if and
only if some finite type of cardinality `n` carries a field structure. This packages the
source's "every prime-power cardinality" assertion together with the converse supplied by
`Fintype.isPrimePow_card_of_field`. -/
theorem isPrimePow_iff_exists_finiteField_card (n : ℕ) :
    IsPrimePow n ↔ ∃ (α : Type u) (_ : Field α) (_ : Fintype α), Fintype.card α = n := sorry

/-- Exercise 19.2.1, prime case `w = 1`: for a prime `p`, the prime field `ZMod p` is a finite
field of cardinality `p ^ 1`. -/
theorem exists_finiteField_card_zmod (p : ℕ) [Fact p.Prime] :
    Fintype.card (ZMod p) = p ^ 1 := sorry

end Ch19

/-
Canonical vocabulary behind Exercise 19.2.1: the canonical finite field of cardinality
`p ^ n`, its cardinality, and the prime-power ↔ finite-field characterizations.
-/
#check @GaloisField
#check @GaloisField.card
#check Fintype.nonempty_field_iff
#check Field.nonempty_iff

end
