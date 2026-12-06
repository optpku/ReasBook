/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch7.Example_7_5_8_Table

/-!
# The displayed multiplication table of `E = (ZMod 2)[X]/(X ^ 2 + X + 1)`

Concrete entries of the four-by-four multiplication table for Shoup's Example 7.40 (carried under
this item's label `Example 7.5.8`). The source displays the table under the bit names
`00, 01, 10, 11` for the classes of `0, 1, X, X + 1`. Each entry below is a named theorem
`prod_mul_pair` for the pair of bit pairs `pair`, and `mul_table` collects them as an explicit
conjunction with the concrete pairs. The entries state the products of the existing named elements
`Ch7.Example_7_5_7.e00`, `e01`, `e10`, `e11`; they use the `CommRing` multiplication on
`AdjoinRoot f` and introduce no second operation. The generic normal-form reduction API
("multiply, then reduce modulo `f`") lives in `Ch7.Example_7_5_8_Table`.
-/

open Polynomial

public section

namespace Ch7

namespace Example_7_5_8

open Example_7_5_7

/-- The `00` row of the table: `00 · x = 00` for the column entries `x`. -/
theorem prod_mul_zero_row :
    (e00 * e00 = e00 ∧ e00 * e01 = e00 ∧ e00 * e10 = e00) ∧ e00 * e11 = e00 :=
  sorry

/-- The `00` column of the table: `x · 00 = 00` for the row entries `x`. -/
theorem prod_mul_zero_col :
    (e00 * e00 = e00 ∧ e01 * e00 = e00 ∧ e10 * e00 = e00) ∧ e11 * e00 = e00 :=
  sorry

/-- The `01` row of the table, `01` acting as a left identity on the named entries. -/
theorem prod_mul_one_row :
    (e01 * e00 = e00 ∧ e01 * e01 = e01 ∧ e01 * e10 = e10) ∧ e01 * e11 = e11 :=
  sorry

/-- The `01` column of the table, `01` acting as a right identity on the named entries. -/
theorem prod_mul_one_col :
    (e00 * e01 = e00 ∧ e01 * e01 = e01 ∧ e10 * e01 = e10) ∧ e11 * e01 = e11 :=
  sorry

/-- The `10` row of the table. -/
theorem prod_mul_e10_row :
    (e10 * e00 = e00 ∧ e10 * e01 = e10 ∧ e10 * e10 = e11) ∧ e10 * e11 = e01 :=
  sorry

/-- The `11` row of the table. -/
theorem prod_mul_e11_row :
    (e11 * e00 = e00 ∧ e11 * e01 = e11 ∧ e11 * e10 = e01) ∧ e11 * e11 = e10 :=
  sorry

/-- The entry `10 · 10 = 11`: `X ^ 2 ≡ X + 1 (mod f)`. -/
theorem prod_mul_e10_e10 : e10 * e10 = e11 :=
  sorry

/-- The entry `10 · 11 = 01`: `X · (X + 1) ≡ 1 (mod f)`. -/
theorem prod_mul_e10_e11 : e10 * e11 = e01 :=
  sorry

/-- The entry `11 · 10 = 01`. -/
theorem prod_mul_e11_e10 : e11 * e10 = e01 :=
  sorry

/-- The entry `11 · 11 = 10`, since `(X + 1) ^ 2 ≡ X (mod f)`. -/
theorem prod_mul_e11_e11 : e11 * e11 = e10 :=
  sorry

/-- The full displayed multiplication table of `E`, with all sixteen entries listing the source's
named elements `00`, `01`, `10`, `11`: `00` row and column zero, `01` row and column the identity,
`10 · 10 = 11`, `10 · 11 = 01`, `11 · 10 = 01`, and `11 · 11 = 10`. -/
theorem mul_table :
    (e00 * e00 = e00 ∧ e00 * e01 = e00 ∧ e00 * e10 = e00) ∧
      (e00 * e11 = e00 ∧ e01 * e00 = e00 ∧ e01 * e01 = e01) ∧
        (e01 * e10 = e10 ∧ e01 * e11 = e11 ∧ e10 * e00 = e00) ∧
          (e10 * e01 = e10 ∧ e10 * e10 = e11 ∧ e10 * e11 = e01) ∧
            (e11 * e00 = e00 ∧ e11 * e01 = e11 ∧ e11 * e10 = e01) ∧
              e11 * e11 = e10 :=
  sorry

end Example_7_5_8

end Ch7

end
