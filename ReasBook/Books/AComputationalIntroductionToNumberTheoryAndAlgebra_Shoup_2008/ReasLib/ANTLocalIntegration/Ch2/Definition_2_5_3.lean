/-
Authors: Yankun Wang
-/

module

public import Mathlib.Data.ZMod.Basic

/-!
# Definition 2.5.3: representing `Z_n` by the symbols `[0], [1], …, [n - 1]`

The source gives an alternative, more concrete approach to constructing the residue ring `Z_n`:
take the `n` "symbols" `[0], [1], …, [n - 1]` as the elements, and define

`[a] + [b] := [(a + b) mod n]`, `[a] · [b] := [(a · b) mod n]`

for `a b ∈ {0, …, n - 1}`, i.e. `[a] + [b] = [a + b]` and `[a] · [b] = [a · b]` reading the
bracket of a natural number as its residue class modulo `n`. The source observes that this
construction is equivalent to the residue-class construction of `Z_n`.

Translations used below: the residue ring `Z_n` is `ZMod n`, and the source's residue range
`{0, …, n - 1}` is the index type `Fin n`. No new object is introduced here: for a positive modulus
the carrier of `ZMod n` *is* `Fin n` (mathlib's `ZMod` is `Fin (n + 1)` on `n + 1 > 0`), and
`Fin n` already carries the modular ring structure whose operations are exactly the source's
`[(a + b) mod n]` and `[(a · b) mod n]` (`Fin.val_add`, `Fin.val_mul`). The canonical owner of the
source's equivalence claim is the ring isomorphism `ZMod.finEquiv : Fin n ≃+* ZMod n`, which sends
the symbol `[a]` to the residue class `[a]` and is the identity on representatives
(`ZMod.finEquiv_apply_val`). The source's operation definitions are recovered as the ring-map
identities `ZMod.finEquiv_add` and `ZMod.finEquiv_mul` together with the representative-level
lemmas `ZMod.add_apply_val` and `ZMod.mul_apply_val`. -/

public section

open scoped Fin.CommRing

namespace ZMod

/-- Definition 2.5.3 (1): the concrete construction of `Z_n` from the `n` symbols
`[0], [1], …, [n - 1]` is equivalent to the residue-class construction. Concretely, the canonical
ring isomorphism `ZMod.finEquiv n : Fin n ≃+* ZMod n` identifies the two constructions: as a map
`Fin n → ZMod n` it is a bijection, so every symbol `[a]` corresponds to exactly one residue class
and conversely. -/
theorem finEquiv_bijective {n : ℕ} [NeZero n] :
    Function.Bijective (finEquiv n : Fin n → ZMod n) :=
  sorry

/-- Definition 2.5.3 (2): the symbol `[a]`, i.e. the residue range index `a ∈ {0, …, n - 1}`, denotes
the residue class `a mod n` under the canonical identification `Fin n ≃+* ZMod n`. -/
theorem finEquiv_apply_val {n : ℕ} [NeZero n] (a : Fin n) : (finEquiv n a).val = (a : ℕ) :=
  sorry

/-- Definition 2.5.3 (3): the residue class of the symbol `[a]` is the class of the natural number `a`,
`ZMod.finEquiv n a = (a : ZMod n)`, the dictionary the source uses when it writes `[a]` for the
residue class of `a` modulo `n`. -/
theorem finEquiv_apply_natCast {n : ℕ} [NeZero n] (a : Fin n) :
    finEquiv n a = ((a : ℕ) : ZMod n) :=
  sorry

/-- Definition 2.5.3 (4): adding the symbols `[a]` and `[b]` adds the corresponding residue
classes, `[a] + [b] = [a + b]` for `a, b ∈ {0, …, n - 1}`. -/
theorem finEquiv_add {n : ℕ} [NeZero n] (a b : Fin n) :
    finEquiv n (a + b) = finEquiv n a + finEquiv n b :=
  sorry

/-- Definition 2.5.3 (5): multiplying the symbols `[a]` and `[b]` multiplies the
corresponding residue classes, `[a] · [b] = [a · b]` for `a, b ∈ {0, …, n - 1}`. -/
theorem finEquiv_mul {n : ℕ} [NeZero n] (a b : Fin n) :
    finEquiv n (a * b) = finEquiv n a * finEquiv n b :=
  sorry

/-- Definition 2.5.3 (6): the source's defining equation
`[a] + [b] := [(a + b) mod n]` reads `(a + b).val = (a.val + b) % n` for `a, b ∈ {0, …, n - 1}`,
the modular addition on the carrier `Fin n`. -/
theorem add_apply_val {n : ℕ} [NeZero n] (a b : Fin n) :
    ((a + b : Fin n) : ℕ) = ((a : ℕ) + b) % n :=
  sorry

/-- Definition 2.5.3 (7): the source's defining equation `[a] · [b] := [(a · b) mod n]` reads
`(a * b).val = (a.val * b) % n` for `a, b ∈ {0, …, n - 1}`, the modular multiplication on the
carrier `Fin n`. -/
theorem mul_apply_val {n : ℕ} [NeZero n] (a b : Fin n) :
    ((a * b : Fin n) : ℕ) = ((a : ℕ) * b) % n :=
  sorry

end ZMod

-- Canonical mathlib owners underlying Definition 2.5.3: the residue-ring structures on the
-- concrete carrier `Fin n`, the modular laws for its operations, and the representative
-- dictionary between `ZMod n` and the naturals.
#check @ZMod.finEquiv
#check ZMod.val_add
#check ZMod.val_mul
#check ZMod.natCast_zmod_val
#check ZMod.val_natCast
#check Fin.val_add
#check Fin.val_mul
#check Fin.val_natCast
#check Fin.val_cast_of_lt
