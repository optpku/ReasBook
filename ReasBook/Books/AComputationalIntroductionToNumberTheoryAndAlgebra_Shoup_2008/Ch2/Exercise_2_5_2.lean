/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.NumberTheory.UnitsSum

/-!
# Exercise 2.5.2: the sum of the inverses of the units modulo `p`

Source (Shoup, Section 2.5 "Residue classes"): for an odd prime `p`, the sum of the inverses of the
elements of `Z_p^*` equals the sum of the elements of `Z_p^*`, and both are `0`.

Translation dictionary: `Z_p` is `ZMod p`, `Z_p^*` is `(ZMod p)ˣ`, and `β ∈ Z_p^*` ranges over
`Finset.univ : Finset (ZMod p)ˣ`. Summands are read in `ZMod p`: `β` is the coercion of a unit and
`β⁻¹` the coercion of its *group* inverse, not a ring inverse applied to a general residue class.
Primality is carried as `[Fact p.Prime]` and oddness as the explicit hypothesis `Odd p`, which is
necessary because the unit group is trivial for `p = 2`.

The reusable statements live in `ReasLib.NumberTheory.UnitsSum` as `ZMod.sum_units_eq_zero`,
`ZMod.sum_units_inv_eq_zero`, and `ZMod.sum_units_inv_eq_sum_units`.
-/

/- Exercise 2.5.2: for an odd prime `p`, `∑ β : (ZMod p)ˣ, (β⁻¹ : ZMod p) = ∑ β : (ZMod p)ˣ, (β : ZMod p) = 0`. -/
#check (ZMod.sum_units_inv_eq_sum_units : ∀ {p : ℕ} [Fact p.Prime], Odd p →
    (∑ β : (ZMod p)ˣ, (β⁻¹ : ZMod p)) = ∑ β : (ZMod p)ˣ, (β : ZMod p))
