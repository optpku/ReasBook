/-
Authors: Yankun Wang
-/

module

public import Mathlib.Data.Nat.Totient

/-!
# Example 6.1.17

Shoup, Example 6.16 (§6.1): the order of the multiplicative group
`ZMod nˣ` — written `Z*_n` or `(Z/n)^*` in the source — is `φ(n)`, where `φ`
is Euler's phi function defined in §2.6.

Translation dictionary used below:
* the source's `Z*_n` is the unit group `(ZMod n)ˣ`;
* the source's Euler phi `φ` is `Nat.totient`;
* the source's "order" of a finite group is `Fintype.card`.

The statement is exactly mathlib's canonical `ZMod.card_units_eq_totient`; this
file is a check-only source bridge and introduces no declarations. The
`#check`s record the canonical owner plus the dictionary
"order of `(ZMod n)ˣ` = `Nat.card` = `Fintype.card`" and
"`n.totient` = #{a < n : Nat.Coprime a n}".
-/

/-
Example 6.1.17 (Shoup Example 6.16): the order of the multiplicative group
`Z*_n = (ZMod n)ˣ` of units of `ZMod n` is Euler's totient `n.totient`.

Translation: order = `Fintype.card`, `Z*_n` = `(ZMod n)ˣ`, `φ` = `n.totient`.
-/
#check (ZMod.card_units_eq_totient :
  ∀ (n : ℕ) [NeZero n] [Fintype (ZMod n)ˣ], Fintype.card (ZMod n)ˣ = n.totient)

-- Bridge: reading `Nat.card` as `Fintype.card` for the "order" presentation.
#check Nat.card_eq_fintype_card

-- Bridge: the totient as the count of residues coprime to `n`.
#check Nat.totient_eq_card_coprime
