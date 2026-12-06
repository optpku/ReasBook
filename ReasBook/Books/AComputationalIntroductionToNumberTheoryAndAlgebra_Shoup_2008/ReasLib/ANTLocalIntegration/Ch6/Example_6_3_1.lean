/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch6.Notation_6_3_2
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.ZMod.QuotientGroup

open scoped Pointwise

/-!
# Example 6.3.1: `a ≡ b (mod nℤ)` is `a ≡ b (mod n)`, and `ℤ ⧸ nℤ` is `ZMod n`

Shoup, Example 6.29 (this item): take the additive group `G := ℤ` and `H := nℤ` for a positive
integer `n`. Then `a ≡ b (mod H)` if and only if `a ≡ b (mod n)`, and the coset `[a]_H` is exactly
the same thing as the residue class `[a]_n ∈ Z_n`.

Both clauses merely identify the concrete case `G := ℤ`, `H := nℤ` of notions already owned by
mathlib: the congruence `a ≡ b (mod H)` is `Ch6.AddCongruentMod` on the subgroup
`AddSubgroup.zmultiples (n : ℤ)`, the congruence `a ≡ b (mod n)` is `Int.ModEq (n : ℤ)`, and
`Z_n` is `ZMod n`. The identification of
cosets in the second clause is the additive-group isomorphism
`Int.quotientZMultiplesNatEquivZMod n : ℤ ⧸ AddSubgroup.zmultiples (n : ℤ) ≃+ ZMod n`, so it is
stated as an equality of quotient classes together with that isomorphism, never as definitional
equality of the two carriers.
-/

public section

namespace Ch6

-- Canonical mathlib/project owners reused by Example 6.3.1: the quotient congruence `a ≡ b (mod H)`
-- (`Ch6.AddCongruentMod`), the integer congruence `Int.ModEq`, the subgroup `nℤ`
-- (`AddSubgroup.zmultiples`), the class-equality characterization of the quotient, and the additive
-- isomorphism `ℤ ⧸ nℤ ≃+ ZMod n` underlying the residue-class identification.
#check @Ch6.AddCongruentMod
#check @Ch6.addCongruentMod_iff
#check @Ch6.addCongruentMod_iff_rightRel
#check @Ch6.mem_leftAddCoset_iff
#check @Int.ModEq
#check @Int.modEq_iff_dvd
#check @Int.mem_zmultiples_iff
#check @AddSubgroup.mem_zmultiples_iff
#check @QuotientAddGroup.eq_iff_sub_mem
#check @QuotientAddGroup.quotientAddEquivOfEq_mk
#check @Int.quotientZMultiplesNatEquivZMod
#check @ZMod.intCast_eq_intCast_iff

/-- Example 6.3.1 (1): with `G := ℤ` and `H := nℤ` for a positive integer `n`, the congruence
`a ≡ b (mod H)` — membership of `a - b` in `H`, i.e. `Ch6.AddCongruentMod` for
`AddSubgroup.zmultiples (n : ℤ)` — holds if and only if `a ≡ b (mod n)`, i.e.
`Int.ModEq (n : ℤ) a b`.
-/
theorem addCongruentMod_zmultiples_iff {n : ℕ} (hn : 0 < n) (a b : ℤ) :
    Ch6.AddCongruentMod (AddSubgroup.zmultiples (n : ℤ)) a b ↔ Int.ModEq (n : ℤ) a b :=
  sorry

/-- Example 6.3.1 (2): with `G := ℤ` and `H := nℤ` for a positive integer `n`, the coset
`[a]_H ∈ ℤ ⧸ nℤ` is the residue class `[a]_n ∈ Z_n`: two quotient classes of
`ℤ ⧸ AddSubgroup.zmultiples (n : ℤ)` coincide exactly when the corresponding classes in `ZMod n`
coincide. This is the class-map layer of the additive-group isomorphism
`Int.quotientZMultiplesNatEquivZMod n`, not definitional equality of the carriers. -/
theorem quotient_zmultiples_eq_residueClass_iff {n : ℕ} (hn : 0 < n) (a b : ℤ) :
    (a : ℤ ⧸ AddSubgroup.zmultiples (n : ℤ)) = b ↔ (a : ZMod n) = (b : ZMod n) :=
  sorry

/-- Example 6.3.1 (3): the underlying class map of the identification in clause (2), the
additive-group isomorphism `Int.quotientZMultiplesNatEquivZMod n` sends the coset `[a]_H` to the
residue class `[a]_n`. -/
theorem quotientZMultiplesNatEquivZMod_apply (n : ℕ) (a : ℤ) :
    Int.quotientZMultiplesNatEquivZMod n (a : ℤ ⧸ AddSubgroup.zmultiples (n : ℤ)) =
      (a : ZMod n) :=
  sorry

end Ch6

end
