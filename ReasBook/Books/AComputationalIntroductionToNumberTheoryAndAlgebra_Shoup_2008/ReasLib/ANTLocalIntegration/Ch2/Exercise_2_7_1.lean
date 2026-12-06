/-
Authors: Yankun Wang
-/

module

public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Data.ZMod.Units

/-!
# Exercise 2.7.1: the units of `ZMod 19` of multiplicative order `18`

Source (Shoup, §2.7, printed there as Exercise 2.26): "Find all elements of `ℤ_19^*` of
multiplicative order `18`."

Translation: `ℤ_19^*` is the unit group `(ZMod 19)ˣ`, of order `Nat.totient 19 = 18`, and the
residue `[2]` is a generator. A power `g ^ e` of an element `g` of order `18` again has order
`18` exactly when `Nat.Coprime e 18` (`Nat.Coprime.orderOf_pow`, `orderOf_pow`), and distinct
exponents below `18` give distinct powers (`Nat.Coprime.pow_left_bijective`). Since
`Nat.totient 18 = 6`, the complete answer consists of the `Nat.totient 18 + 1 = 7` powers
`[2] ^ e` with `e ∈ {1, 5, 7, 11, 13, 17}`, i.e. of the identity `[1]` together with
`[2], [3], [10], [13], [14], [15]` obtained by enumerating `[2] ^ e` for `0 ≤ e < 18`
(the sequence `2, 4, 8, 16, 13, 7, 14, 9, 18, 17, 15, 11, 3, 6, 12, 5, 10` at exponents
`1, …, 17`). In particular `[2]` has multiplicative order `18`, since
`[2] ^ 9 = [18] ≠ [1]` and no smaller positive exponent kills it.
-/

public section

namespace ZMod

/-- The explicit generator `[2]` of the unit group `ℤ_19^*`. -/
abbrev unitsGenerator : (ZMod 19)ˣ :=
  ZMod.unitOfCoprime 2 (by decide)

/-- The underlying residue of `unitsGenerator` is `[2]` modulo `19`. -/
theorem unitsGenerator_coe : ((unitsGenerator : (ZMod 19)ˣ) : ZMod 19) = 2 :=
  ZMod.coe_unitOfCoprime 2 _

/-- The explicit exponents of the answer: the `e < 18` with `Nat.Coprime e 18`. -/
def unitsOrderEighteenExponents : Finset ℕ :=
  {1, 5, 7, 11, 13, 17}

/-- Membership in `unitsOrderEighteenExponents` is exactly being a natural number `e < 18`
that is coprime to `18`. -/
theorem mem_unitsOrderEighteenExponents (e : ℕ) :
    e ∈ unitsOrderEighteenExponents ↔ e < 18 ∧ Nat.Coprime e 18 := sorry

/-- The exponent data has `7 = Nat.totient 18 + 1` elements. -/
theorem unitsOrderEighteenExponents_card :
    unitsOrderEighteenExponents.card = 6 := sorry

/-- A power `[2] ^ e` of the generator has multiplicative order `18` exactly when `e` is one
of the listed exponents. -/
theorem orderOf_unitsGenerator_pow_eq_eighteen_iff (e : ℕ) :
    orderOf (unitsGenerator ^ e) = 18 ↔ e % 18 ∈ unitsOrderEighteenExponents := sorry

/-- Exercise 2.7.1 (1): the complete set of elements of `ℤ_19^*` of multiplicative order `18`,
namely the identity `[1] = [2] ^ 0` and the six powers `[2], [3], [10], [13], [14], [15]`,
i.e. the powers `[2] ^ e` for the exponents `e ∈ {1, 5, 7, 11, 13, 17}`. -/
def unitsOrderEighteen : Finset (ZMod 19)ˣ :=
  unitsOrderEighteenExponents.image fun e ↦ unitsGenerator ^ e

/-- Exercise 2.7.1 (2): the residues modulo `19` of the answer, namely the classes
`{1, 2, 3, 10, 13, 14, 15}`, obtained as the coercion image of `unitsOrderEighteen`. -/
def unitsOrderEighteenResidues : Finset (ZMod 19) :=
  unitsOrderEighteen.image fun u ↦ ((u : (ZMod 19)ˣ) : ZMod 19)

/-- The `7` powers `[2] ^ e`, `e` in `unitsOrderEighteenExponents`, are distinct, so the
answer has `7` elements. -/
theorem unitsOrderEighteen_card : unitsOrderEighteen.card = 6 := sorry

/-- A unit `u` of `ℤ_19^*` has multiplicative order `18` if and only if it is one of the
listed powers `[2] ^ e`. -/
theorem orderOf_eq_eighteen_iff (u : (ZMod 19)ˣ) :
    orderOf u = 18 ↔ u ∈ unitsOrderEighteen := sorry

/-- The residue view of the answer consists of exactly the classes of the units of order `18`:
`x` is one of the classes in `{1, 2, 3, 10, 13, 14, 15}` if and only if `x` is the
class of a unit of `ℤ_19^*` of multiplicative order `18`. -/
theorem mem_unitsOrderEighteenResidues_iff (x : ZMod 19) :
    x ∈ unitsOrderEighteenResidues ↔
      ∃ u : (ZMod 19)ˣ, orderOf u = 18 ∧ (u : ZMod 19) = x := sorry

/-- The residue view has `7` elements. -/
theorem unitsOrderEighteenResidues_card : unitsOrderEighteenResidues.card = 6 := sorry

/-- All six residues of multiplicative order 18, in increasing order. -/
theorem unitsOrderEighteenResidues_eq :
    unitsOrderEighteenResidues = ({2, 3, 10, 13, 14, 15} : Finset (ZMod 19)) := by
  decide

end ZMod
