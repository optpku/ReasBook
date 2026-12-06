/-
Authors: Yankun Wang
-/

module

public import Mathlib.Data.ZMod.Units
public import Mathlib.Data.Nat.Totient

/-!
# Example 6.1.9: the multiplicative group `Z*_n` of units modulo `n`

Shoup, Example 6.9 (§6.1): the set `Z*_n` of residue classes `[a]_n` with `gcd(a, n) = 1`
forms an abelian group under multiplication, with identity `[1]_n`; and if `b` is a
multiplicative inverse of `a` modulo `n`, then `[b]_n` is the inverse of `[a]_n`.

Translation dictionary used below:
* the source's `Z*_n` is mathlib's unit group `(ZMod n)ˣ`;
* the source's residue class `[a]_n` is `(a : ZMod n)`;
* the source's condition `gcd(a, n) = 1` is `Nat.Coprime a n`.

The "abelian group" clause is not reproved: mathlib already owns it as the canonical
instance `CommGroup (ZMod n)ˣ`, obtained automatically from `CommMonoid (ZMod n)` via
`Units.instCommGroupUnits`. The source's two displayed clauses (the membership reading of
`Z*_n` and the identity `[1]_n`) are recorded as the source-facing bridge theorems below, and
the remaining vocabulary is bound to its canonical owners in the trailing `#check` block.
-/

public section

namespace Ch6

/-- Example 6.1.9 (1): the source's `Z*_n` consists exactly of the residue classes `[a]_n` with
`gcd(a, n) = 1`. A residue class `a` is a unit of `ZMod n` precisely when `Nat.Coprime a n`; the
forward construction is `ZMod.unitOfCoprime` and the reverse reading `Z*_n ⊆ {[a] : gcd(a, n) = 1}`
is recorded by the companion bridge below. -/
theorem mem_zStar_iff_coprime (a n : ℕ) :
    IsUnit (a : ZMod n) ↔ Nat.Coprime a n := sorry

/-- Example 6.1.9 (2): every residue class `[a]_n` with `gcd(a, n) = 1` lies in `Z*_n`,
i.e. is a unit of `ZMod n`; concretely `ZMod.unitOfCoprime a h` packages `[a]_n` as an
element of `(ZMod n)ˣ` whose underlying residue class is `[a]_n`. -/
theorem zStar_unitOfCoprime (a n : ℕ) (h : Nat.Coprime a n) :
    ((ZMod.unitOfCoprime a h : (ZMod n)ˣ) : ZMod n) = (a : ZMod n) := sorry

/-- Example 6.1.9 (3): every element of `Z*_n` is a residue class `[a]_n` with `gcd(a, n) = 1`; the
underlying representative `(↑u).val` of a unit `u : (ZMod n)ˣ` is coprime to `n`. -/
theorem coprime_of_mem_zStar (u : (ZMod n)ˣ) : Nat.Coprime (u : ZMod n).val n := sorry

/-- Example 6.1.9 (4): the source's identity `[1]_n` is the identity element of
`Z*_n = (ZMod n)ˣ`; its underlying residue class is `1` in `ZMod n`. -/
theorem zStar_one_eq (n : ℕ) : ((1 : (ZMod n)ˣ) : ZMod n) = 1 := sorry

/-- Example 6.1.9 (5): if `b` is a multiplicative inverse of `a` modulo `n`, i.e.
`[a]_n · [b]_n = 1` in `ZMod n`, then the residue class `[b]_n` is the inverse of `[a]_n` in
`Z*_n = (ZMod n)ˣ`; the coprimality hypotheses `ha`, `hb` are exactly the well-posedness
condition making `[a]_n` and `[b]_n` elements of `Z*_n`. -/
theorem zStar_inv_of_inverse (a b n : ℕ) (h : (a : ZMod n) * (b : ZMod n) = 1)
    (ha : Nat.Coprime a n) (hb : Nat.Coprime b n) :
    (((ZMod.unitOfCoprime a ha)⁻¹ : (ZMod n)ˣ) : ZMod n) = (b : ZMod n) := sorry

-- Canonical mathlib owners of the source's `Z*_n` and `[a]_n` vocabulary.
#check ZMod.unitOfCoprime
#check ZMod.coe_unitOfCoprime
#check ZMod.val_coe_unit_coprime
#check ZMod.isUnit_iff_coprime
#check ZMod.unitsEquivCoprime
#check Units.val_one
#check Units.val_inv_eq_inv_val

end Ch6
