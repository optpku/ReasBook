/-
Authors: Yankun Wang
-/

module

public import Mathlib.Data.ZMod.QuotientGroup

/-!
# Example 6.3.4: `Z_n` is the quotient group `ℤ / nℤ`

For each `n ≥ 1`, the group `Z_n` is precisely the quotient group `ℤ / nℤ`, i.e. the quotient
group `ℤ ⧸ AddSubgroup.zmultiples (n : ℤ)` of the additive group of integers by the subgroup
`nℤ`. Mathlib's canonical additive equivalence

`Int.quotientZMultiplesNatEquivZMod n : ℤ ⧸ AddSubgroup.zmultiples (n : ℤ) ≃+ ZMod n`

carries exactly this identification; the class level reading, that the coset of `a` is sent to
the residue class of `a`, is the companion `Ch6.quotientZMultiplesNatEquivZMod_apply` of
Example 6.3.1.
-/

public section

/- Example 6.3.4: `Z_n` is precisely the quotient group `ℤ / nℤ`.
For each `n : ℕ`, `ℤ ⧸ AddSubgroup.zmultiples (n : ℤ) ≃+ ZMod n`. -/
#check (Int.quotientZMultiplesNatEquivZMod :
  (n : ℕ) → ℤ ⧸ AddSubgroup.zmultiples (n : ℤ) ≃+ ZMod n)

end
