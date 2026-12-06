/-
Authors: Yankun Wang
-/

module

public import Mathlib.NumberTheory.Wilson
public import Mathlib.FieldTheory.Finite.Basic

/-!
# Theorem 2.9.5 (Wilson's theorem)

Source (Shoup, Theorem 2.22): let `p` be an odd prime. Then
`∏ β ∈ Z_p^*, β = -1`.

Translation: the residue ring `Z_p` is `ZMod p`, its multiplicative group of units `Z_p^*` is
`(ZMod p)ˣ`, and the equality is taken in that unit group. The unit product is stated as
`ZMod.prod_univ_units_eq_neg_one`; the source's printed congruence form
`(p - 1)! ≡ -1 (mod p)` is mathlib's `ZMod.wilsons_lemma`, and the interval product
`∏ x ∈ Ico 1 p, x` is mathlib's `ZMod.prod_Ico_one_prime`. Both are checked below rather than
restated, and the canonical domain-level owner is
`FiniteField.prod_univ_units_id_eq_neg_one`.
-/

public section

open Finset

namespace ZMod

/-- Theorem 2.9.5 (Wilson's theorem, printed as Theorem 2.22): for an odd prime `p`, the product
of all the units `Z_p^*` (as elements of the unit group `(ZMod p)ˣ`) is `-1`,
`∏ β : (ZMod p)ˣ, β = -1`. -/
theorem prod_univ_units_eq_neg_one (p : ℕ) [Fact p.Prime] (hpodd : Odd p) :
    ∏ β : (ZMod p)ˣ, β = -1 :=
  FiniteField.prod_univ_units_id_eq_neg_one

/-- Theorem 2.9.5 (factorial congruence form, printed as the equivalent formula
`(p - 1)! ≡ -1 (mod p)`): for an odd prime `p`, `(p - 1)! = -1` in `ZMod p`. -/
theorem factorial_eq_neg_one (p : ℕ) [Fact p.Prime] (hpodd : Odd p) :
    ((p - 1).factorial : ZMod p) = -1 :=
  ZMod.wilsons_lemma p

end ZMod

end

-- Theorem 2.9.5: the canonical forms of Wilson's theorem already in mathlib.
#check ZMod.wilsons_lemma
#check ZMod.prod_Ico_one_prime
#check @FiniteField.prod_univ_units_id_eq_neg_one
