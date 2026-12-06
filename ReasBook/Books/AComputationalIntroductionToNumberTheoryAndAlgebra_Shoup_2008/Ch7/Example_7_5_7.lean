/-
Authors: Yankun Wang
-/

module
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.GroupTheory.SpecificGroups.KleinFour
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch7.Example_7_5_7_Addition

/-!
# Example 7.5.7: the field `E = (ZMod 2)[X]/(X ^ 2 + X + 1)` and its four named elements

Shoup, Example 7.40 (source lines ~11307–11340), carried under this item's label `Example 7.5.7`:

See Shoup, *A Computational Introduction to Number Theory and Algebra* (2008), PDF p. 206.






See Shoup, *A Computational Introduction to Number Theory and Algebra* (2008), PDF p. 206.




No new ring owner is introduced. The polynomial is `f := X ^ 2 + X + 1 : (ZMod 2)[X]`; the
quotient ring `E := Z₂[X]/(f)` is mathlib's `AdjoinRoot f := Polynomial (ZMod 2) ⧸ span {f}`, the
residue class `[·]_f` is `AdjoinRoot.mk f`, the class of `X` is `AdjoinRoot.root f`, and the
elements `00, 01, 10, 11` are `0`, `1`, `root f`, `root f + 1`. The decoding `(coeff 0, coeff 1)`
and the concrete additive equivalence `toProd : E ≃+ Z₂ × Z₂` live in the reusable flat companion
module `Ch7.Example_7_5_7_Addition`, together with the named `Field E` instance and the additive
Klein-four instance.

The source-facing entries below are atomic: the four residue-class identifications, the sixteen
cells of each displayed `4 × 4` table, both two-sided identity statements, the bit-wise exclusive-or
law, the concrete additive equivalence, the exhaustion of `E` by the four names, the field instance,
the nonvanishing of `10` and `11`, and their multiplicative orders. Labels carry contiguous suffixes
`Example 7.5.7 (1)`, `(2)`, … .
-/
public section

namespace Ch7

open Example_7_5_7

/-- Example 7.5.7 (1) (the additive group of `E` is `Z₂ × Z₂`): the concrete additive
equivalence `toProd` identifies the additive group of `E := Z₂[X]/(f)` with `ZMod 2 × ZMod 2`,
reading each class through the `(coeff 0, coeff 1)` pair of its canonical degree-`< 2`
representative. -/
noncomputable def example_7_5_7_additive_kleinFour_equiv : E ≃+ (ZMod 2 × ZMod 2) :=
  toProd

/-- Example 7.5.7 (2) (the name `00` is the residue class `[0]_f`): the source's element `00` is
`AdjoinRoot.mk f 0`, the residue class of `0` modulo `f`. -/
theorem example_7_5_7_00_eq_mk :
    e00 = AdjoinRoot.mk f 0 :=
  sorry

/-- Example 7.5.7 (3) (the name `01` is the residue class `[1]_f`): the source's element `01` is
`AdjoinRoot.mk f 1`, the residue class of `1` modulo `f`. -/
theorem example_7_5_7_01_eq_mk :
    e01 = AdjoinRoot.mk f 1 :=
  sorry

/-- Example 7.5.7 (4) (the name `10` is the residue class `[X]_f`): the source's element `10` is
`AdjoinRoot.mk f X = AdjoinRoot.root f`, the residue class of `X` modulo `f`. -/
theorem example_7_5_7_10_eq_mk :
    e10 = AdjoinRoot.mk f Polynomial.X :=
  sorry

/-- Example 7.5.7 (5) (the name `11` is the residue class `[X + 1]_f`): the source's element `11`
is `AdjoinRoot.mk f (X + 1)`, the residue class of `X + 1` modulo `f`. -/
theorem example_7_5_7_11_eq_mk :
    e11 = AdjoinRoot.mk f (Polynomial.X + 1) :=
  sorry
/-- Example 7.5.7 (6) (the `00` row of the addition table): `00 + 00 = 00`. -/
theorem example_7_5_7_add_table_00_00 :
    e00 + e00 = e00 :=
  sorry

/-- Example 7.5.7 (7) (the `00` row of the addition table): `00 + 01 = 01`. -/
theorem example_7_5_7_add_table_00_01 :
    e00 + e01 = e01 :=
  sorry

/-- Example 7.5.7 (8) (the `00` row of the addition table): `00 + 10 = 10`. -/
theorem example_7_5_7_add_table_00_10 :
    e00 + e10 = e10 :=
  sorry

/-- Example 7.5.7 (9) (the `00` row of the addition table): `00 + 11 = 11`. -/
theorem example_7_5_7_add_table_00_11 :
    e00 + e11 = e11 :=
  sorry

/-- Example 7.5.7 (10) (the `01` row of the addition table): `01 + 00 = 01`. -/
theorem example_7_5_7_add_table_01_00 :
    e01 + e00 = e01 :=
  sorry

/-- Example 7.5.7 (11) (the `01` row of the addition table): `01 + 01 = 00`. -/
theorem example_7_5_7_add_table_01_01 :
    e01 + e01 = e00 :=
  sorry

/-- Example 7.5.7 (12) (the `01` row of the addition table): `01 + 10 = 11`. -/
theorem example_7_5_7_add_table_01_10 :
    e01 + e10 = e11 :=
  sorry

/-- Example 7.5.7 (13) (the `01` row of the addition table): `01 + 11 = 10`. -/
theorem example_7_5_7_add_table_01_11 :
    e01 + e11 = e10 :=
  sorry

/-- Example 7.5.7 (14) (the `10` row of the addition table): `10 + 00 = 10`. -/
theorem example_7_5_7_add_table_10_00 :
    e10 + e00 = e10 :=
  sorry

/-- Example 7.5.7 (15) (the `10` row of the addition table): `10 + 01 = 11`. -/
theorem example_7_5_7_add_table_10_01 :
    e10 + e01 = e11 :=
  sorry

/-- Example 7.5.7 (16) (the `10` row of the addition table): `10 + 10 = 00`. -/
theorem example_7_5_7_add_table_10_10 :
    e10 + e10 = e00 :=
  sorry

/-- Example 7.5.7 (17) (the `10` row of the addition table): `10 + 11 = 01`. -/
theorem example_7_5_7_add_table_10_11 :
    e10 + e11 = e01 :=
  sorry

/-- Example 7.5.7 (18) (the `11` row of the addition table): `11 + 00 = 11`. -/
theorem example_7_5_7_add_table_11_00 :
    e11 + e00 = e11 :=
  sorry

/-- Example 7.5.7 (19) (the `11` row of the addition table): `11 + 01 = 10`. -/
theorem example_7_5_7_add_table_11_01 :
    e11 + e01 = e10 :=
  sorry

/-- Example 7.5.7 (20) (the `11` row of the addition table): `11 + 10 = 01`. -/
theorem example_7_5_7_add_table_11_10 :
    e11 + e10 = e01 :=
  sorry

/-- Example 7.5.7 (21) (the `11` row of the addition table): `11 + 11 = 00`. -/
theorem example_7_5_7_add_table_11_11 :
    e11 + e11 = e00 :=
  sorry

/-- Example 7.5.7 (22) (addition is bit-wise exclusive-or): for all `a b : E`, addition in `E`
is read through `bitsFun` as the pointwise `ZMod 2` addition of the bit pairs, the
source's "bit-wise exclusive-or of their names". -/
theorem example_7_5_7_add_xor (a b : E) :
    bitsFun (a + b) = bitsFun a + bitsFun b :=
  sorry

/-- Example 7.5.7 (23) (the four named elements are all of `E`): the elements `00`, `01`, `10`,
`11` exhaust `E`. -/
theorem example_7_5_7_univ_eq (x : E) :
    x = e00 ∨ x = e01 ∨
      x = e10 ∨ x = e11 :=
  sorry

/-- Example 7.5.7 (24) (`00` acts as the additive identity): the named element `00` is a left
identity for addition in `E`. -/
theorem example_7_5_7_e00_add_left (x : E) :
    e00 + x = x :=
  sorry

/-- Example 7.5.7 (25) (`00` acts as the additive identity): the named element `00` is a right
identity for addition in `E`. -/
theorem example_7_5_7_e00_add_right (x : E) :
    x + e00 = x :=
  sorry

/-- Example 7.5.7 (26) (the `00` row of the multiplication table): `00 * 00 = 00`. -/
theorem example_7_5_7_mul_table_00_00 :
    e00 * e00 = e00 :=
  sorry

/-- Example 7.5.7 (27) (the `00` row of the multiplication table): `00 * 01 = 00`. -/
theorem example_7_5_7_mul_table_00_01 :
    e00 * e01 = e00 :=
  sorry

/-- Example 7.5.7 (28) (the `00` row of the multiplication table): `00 * 10 = 00`. -/
theorem example_7_5_7_mul_table_00_10 :
    e00 * e10 = e00 :=
  sorry

/-- Example 7.5.7 (29) (the `00` row of the multiplication table): `00 * 11 = 00`. -/
theorem example_7_5_7_mul_table_00_11 :
    e00 * e11 = e00 :=
  sorry

/-- Example 7.5.7 (30) (the `01` row of the multiplication table): `01 * 00 = 00`. -/
theorem example_7_5_7_mul_table_01_00 :
    e01 * e00 = e00 :=
  sorry

/-- Example 7.5.7 (31) (the `01` row of the multiplication table): `01 * 01 = 01`. -/
theorem example_7_5_7_mul_table_01_01 :
    e01 * e01 = e01 :=
  sorry

/-- Example 7.5.7 (32) (the `01` row of the multiplication table): `01 * 10 = 10`. -/
theorem example_7_5_7_mul_table_01_10 :
    e01 * e10 = e10 :=
  sorry

/-- Example 7.5.7 (33) (the `01` row of the multiplication table): `01 * 11 = 11`. -/
theorem example_7_5_7_mul_table_01_11 :
    e01 * e11 = e11 :=
  sorry

/-- Example 7.5.7 (34) (the `10` row of the multiplication table): `10 * 00 = 00`. -/
theorem example_7_5_7_mul_table_10_00 :
    e10 * e00 = e00 :=
  sorry

/-- Example 7.5.7 (35) (the `10` row of the multiplication table): `10 * 01 = 10`. -/
theorem example_7_5_7_mul_table_10_01 :
    e10 * e01 = e10 :=
  sorry

/-- Example 7.5.7 (36) (the `10` row of the multiplication table): `10 * 10 = 11`, since
`X ^ 2 ≡ X + 1 (mod f)`. -/
theorem example_7_5_7_mul_table_10_10 :
    e10 * e10 = e11 :=
  sorry

/-- Example 7.5.7 (37) (the `10` row of the multiplication table): `10 * 11 = 01`, since
`X · (X + 1) ≡ X ^ 2 + X ≡ (X + 1) + X ≡ 1 (mod f)`. -/
theorem example_7_5_7_mul_table_10_11 :
    e10 * e11 = e01 :=
  sorry

/-- Example 7.5.7 (38) (the `11` row of the multiplication table): `11 * 00 = 00`. -/
theorem example_7_5_7_mul_table_11_00 :
    e11 * e00 = e00 :=
  sorry

/-- Example 7.5.7 (39) (the `11` row of the multiplication table): `11 * 01 = 11`. -/
theorem example_7_5_7_mul_table_11_01 :
    e11 * e01 = e11 :=
  sorry

/-- Example 7.5.7 (40) (the `11` row of the multiplication table): `11 * 10 = 01`. -/
theorem example_7_5_7_mul_table_11_10 :
    e11 * e10 = e01 :=
  sorry

/-- Example 7.5.7 (41) (the `11` row of the multiplication table): `11 * 11 = 10`, since
`(X + 1) ^ 2 ≡ X ^ 2 + 1 ≡ (X + 1) + 1 ≡ X (mod f)`. -/
theorem example_7_5_7_mul_table_11_11 :
    e11 * e11 = e10 :=
  sorry

/-- Example 7.5.7 (42) (`01` acts as the multiplicative identity): the named element `01` is a
left identity for multiplication in `E`. -/
theorem example_7_5_7_e01_mul_left (x : E) :
    e01 * x = x :=
  sorry

/-- Example 7.5.7 (43) (`01` acts as the multiplicative identity): the named element `01` is a
right identity for multiplication in `E`. -/
theorem example_7_5_7_e01_mul_right (x : E) :
    x * e01 = x :=
  sorry

/-- Example 7.5.7 (44) (`E` is in fact a field): `E := Z₂[X]/(f)` carries the canonical
`Field E` instance supplied by `AdjoinRoot.instField` from the irreducibility of `f`. The
invertibility of non-zero elements is exposed separately as
`example_7_5_7_exists_inv`. -/
noncomputable instance example_7_5_7_isField : Field E :=
  instField

/-- Example 7.5.7 (45) (`10` is non-zero in `E`): the residue class `[X]_f` is not zero. -/
theorem example_7_5_7_e10_ne_zero : e10 ≠ 0 :=
  sorry

/-- Example 7.5.7 (46) (`11` is non-zero in `E`): the residue class `[X + 1]_f` is not zero. -/
theorem example_7_5_7_e11_ne_zero : e11 ≠ 0 :=
  sorry

/-- Example 7.5.7 (47) (`E*` is cyclic): the unit group `Eˣ` of `E` is cyclic. The concrete
generator content — that `10` and `11` generate `Eˣ` — is recorded by
`example_7_5_7_closure_e10_e11` and the order theorems below. -/
instance example_7_5_7_units_isCyclic : IsCyclic Eˣ :=
  sorry

/-- Example 7.5.7 (48) (`10` has multiplicative order `3` in `E*`): the unit
`Units.mk0 e10 example_7_5_7_e10_ne_zero` has order `3`. -/
theorem example_7_5_7_e10_orderOf :
    orderOf (Units.mk0 e10 example_7_5_7_e10_ne_zero) = 3 :=
  sorry

/-- Example 7.5.7 (49) (`11` has multiplicative order `3` in `E*`): the unit
`Units.mk0 e11 example_7_5_7_e11_ne_zero` has order `3`. -/
theorem example_7_5_7_e11_orderOf :
    orderOf (Units.mk0 e11 example_7_5_7_e11_ne_zero) = 3 :=
  sorry

end Ch7

-- Canonical mathlib owners reused by Example 7.5.7, plus the source-facing bridge declarations.
#check @AdjoinRoot
#check @AdjoinRoot.mk
#check @AdjoinRoot.of
#check @AdjoinRoot.root
#check @AdjoinRoot.mk_C
#check @AdjoinRoot.mk_X
#check @AdjoinRoot.mk_eq_mk
#check @AdjoinRoot.mk_ne_zero_of_degree_lt
#check @AdjoinRoot.instField
#check @AdjoinRoot.span_maximal_of_irreducible
#check @Ch7.Example_7_5_7.f
#check @Ch7.Example_7_5_7.E
#check @Ch7.Example_7_5_7.e00
#check @Ch7.Example_7_5_7.e01
#check @Ch7.Example_7_5_7.e10
#check @Ch7.Example_7_5_7.e11
#check @Ch7.Example_7_5_7.toProd
#check @Ch7.Example_7_5_7.add_xor
#check @Ch7.Example_7_5_7.bitsFun
#check @Ch7.Example_7_5_7.card_E
#check @Ch7.Example_7_5_7.isAddKleinFour
#check @Ch7.example_7_5_7_additive_kleinFour_equiv
#check @Ch7.example_7_5_7_00_eq_mk
#check @Ch7.example_7_5_7_01_eq_mk
#check @Ch7.example_7_5_7_10_eq_mk
#check @Ch7.example_7_5_7_11_eq_mk
#check @Ch7.example_7_5_7_add_table_00_00
#check @Ch7.example_7_5_7_add_table_11_11
#check @Ch7.example_7_5_7_add_xor
#check @Ch7.example_7_5_7_univ_eq
#check @Ch7.example_7_5_7_e00_add_left
#check @Ch7.example_7_5_7_e00_add_right
#check @Ch7.example_7_5_7_mul_table_00_00
#check @Ch7.example_7_5_7_mul_table_11_11
#check @Ch7.example_7_5_7_e01_mul_left
#check @Ch7.example_7_5_7_e01_mul_right
#check @Ch7.example_7_5_7_isField
#check @Ch7.example_7_5_7_e10_ne_zero
#check @Ch7.example_7_5_7_e11_ne_zero
#check @Ch7.example_7_5_7_units_isCyclic
#check @Ch7.example_7_5_7_e10_orderOf
#check @Ch7.example_7_5_7_e11_orderOf
