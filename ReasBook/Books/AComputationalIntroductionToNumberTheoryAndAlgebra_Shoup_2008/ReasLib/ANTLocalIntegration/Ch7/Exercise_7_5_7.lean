/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.Field.IsField
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Basic
public import Mathlib.RingTheory.Ideal.Span

/-!
# Exercise 7.5.7: the quotient ring `ℤ₂[X]/(X² + X)` is not a field

Shoup, §7.3 Ideals and quotient rings (Exercise 7.31 in the source numbering, carried under this
item's label `Exercise 7.5.7`): write down the multiplication table for `ℤ₂[X]/(X² + X)`, and
decide whether this quotient ring is a field.

No new mathematical owner is introduced. The ring `ℤ₂[X]` is mathlib's `Polynomial (ZMod 2)`, the
principal ideal `(X² + X)` is recorded below as the named abbreviation
`Ch7.exercise_7_5_7_ideal = Ideal.span {Polynomial.X ^ 2 + Polynomial.X}`, its quotient is the
canonical residue class ring `Polynomial (ZMod 2) ⧸ Ch7.exercise_7_5_7_ideal` obtained from
mathlib's `Ideal.Quotient` by the ideal defined in this file, following Definition 7.5.5, and
"is a field" is the data-free predicate `IsField`, exactly as in the sibling items
`Ch7/Example_7_2_3.lean` and `Ch7/Exercise_7_5_14.lean`.

The source's multiplication table is recorded as the pair-indexed law `exercise_7_5_7_mul_table`
over the residue classes of `a + b·X` for `a b : ZMod 2`, together with the individual rows that
exhibit the zero divisors. The four residue classes have representatives `0`, `1`, `X`, `X + 1`.
Over `ℤ₂` one has `X ^ 2 ≡ X + 1`, since `X ^ 2 + X = X ^ 2 - X` is `0` in the quotient; in
particular `X ^ 2 = X + 1`, `X · (X + 1) = X ^ 2 + X ≡ 0`, `(X + 1) ^ 2 = X ^ 2 + 1 ≡ X`, and
`X + (X + 1) = 1` is the identity of the unit group `{1, X + 1}`. The answer to the source question
is therefore *no*: `X` and `X + 1` are nonzero zero divisors, so the quotient ring has zero
divisors and is not a field.

The main labeled entries are the multiplication-table law and the field-ness verdict, a thin
source-facing bridge over mathlib's `IsField`; the companions record the individual rows that
exhibit the zero divisors and that the classes are nonzero. All bodies are `:= sorry`: this is the
statement stage.
-/

public section

open Polynomial

namespace Ch7

/-- The principal ideal `(X² + X) = (X(X + 1))` of `ℤ₂[X]` whose quotient is the source's ring
`ℤ₂[X]/(X² + X)`. This is mathlib's `Ideal.span {X ^ 2 + X}`; it is named here because it is the
fixed object of every declaration of this item, and `X² + X` is not monic, so the source's
§7.5.5 principal-ideal vocabulary is the appropriate owner. -/
noncomputable abbrev exercise_7_5_7_ideal : Ideal (Polynomial (ZMod 2)) :=
  Ideal.span {Polynomial.X ^ 2 + Polynomial.X}

/-- **Exercise 7.5.7**. The residue class of `a + b·X` in `ℤ₂[X]/(X² + X)`, where the first
coordinate `a` is the coefficient of `1` and the second coordinate `b` is the coefficient of `X`.
The pairs `(0,0)`, `(1,0)`, `(0,1)`, `(1,1)` name the source's four classes
`0`, `1`, `X`, `X + 1`. -/
noncomputable def exercise_7_5_7_class (p : ZMod 2 × ZMod 2) :
    Polynomial (ZMod 2) ⧸ exercise_7_5_7_ideal :=
  Ideal.Quotient.mk exercise_7_5_7_ideal (Polynomial.C p.1 + Polynomial.C p.2 * Polynomial.X)

/-- **Exercise 7.5.7**. The multiplication table of `ℤ₂[X]/(X² + X)`, stated for all residue
classes `a + b·X` and `c + d·X`: the product is the class of
`a·c + (a·d + b·c)·X + b·d·X ^ 2`, and over `ℤ₂` the relation `X ^ 2 ≡ X + 1` rewrites this to
`(a·c + b·d) + (a·d + b·c + b·d)·X`. Rows are indexed by the first factor, columns by the second. -/
theorem exercise_7_5_7_mul_table (a b c d : ZMod 2) :
    exercise_7_5_7_class (a, b) * exercise_7_5_7_class (c, d) =
      exercise_7_5_7_class (a * c, a * d + b * c + b * d) :=
  sorry

/-- **Exercise 7.5.7**. Shoup, §7.3 (Exercise 7.31): the quotient ring `ℤ₂[X]/(X² + X)` is *not* a
field, answering the source's question "Is this a field?" negatively. The quotient ring is mathlib's
residue class ring `Polynomial (ZMod 2) ⧸ Ch7.exercise_7_5_7_ideal`, obtained from mathlib's
`Ideal.Quotient` by the ideal defined in this file, following Definition 7.5.5, and field-ness is
the data-free predicate `IsField`. Concretely the quotient has the four residue classes of
`0, 1, X, X + 1` with `X ^ 2 ≡ X + 1` and `X · (X + 1) ≡ 0`, so `X` and `X + 1` are nonzero zero
divisors, contradicting the unit property of an `IsField` ring. No monicity or irreducibility
hypothesis is needed or added. -/
theorem exercise_7_5_7_not_isField :
    ¬ IsField (Polynomial (ZMod 2) ⧸ exercise_7_5_7_ideal) :=
  sorry

/-- **Exercise 7.5.7**. The row of the source's multiplication table exhibiting the zero divisors:
the residue class of `X` and the residue class of `X + 1` multiply to `0`, since
`X · (X + 1) = X ^ 2 + X` lies in the ideal `(X ^ 2 + X)`. This is the element-level counterpart of
`Ch7.exercise_7_5_7_not_isField` and shows why `ℤ₂[X]/(X² + X)` is not a field. -/
theorem exercise_7_5_7_X_mul_X_add_one_eq_zero :
    exercise_7_5_7_class (0, 1) * exercise_7_5_7_class (1, 1) = 0 :=
  sorry

/-- **Exercise 7.5.7**. The middle row of the source's multiplication table:
in `ℤ₂[X]/(X² + X)` the square of the residue class of `X` is the residue class of `X + 1`, because
`X ^ 2 + X ≡ 0` forces `X ^ 2 ≡ -X = X + 1` over `ℤ₂`. This is the relation that collapses the
residue classes of `0, 1, X, X + 1` and closes the multiplication table. -/
theorem exercise_7_5_7_X_sq_eq_X :
    exercise_7_5_7_class (0, 1) ^ 2 = exercise_7_5_7_class (0, 1) :=
  sorry

/-- **Exercise 7.5.7**. The row of the source's multiplication table for the class of `X + 1`:
`(X + 1) ^ 2 ≡ X ^ 2 + 1 ≡ (X + 1) + 1 = X` over `ℤ₂`. -/
theorem exercise_7_5_7_X_add_one_sq_eq_self :
    exercise_7_5_7_class (1, 1) ^ 2 = exercise_7_5_7_class (1, 1) :=
  sorry

/-- **Exercise 7.5.7**. The residue class of `X` in `ℤ₂[X]/(X² + X)` is nonzero, so it is a
nonzero zero divisor together with `X + 1`. -/
theorem exercise_7_5_7_class_X_ne_zero :
    exercise_7_5_7_class (0, 1) ≠ 0 :=
  sorry

/-- **Exercise 7.5.7**. The residue class of `X + 1` in `ℤ₂[X]/(X² + X)` is nonzero, so it is a
nonzero zero divisor together with `X`. -/
theorem exercise_7_5_7_class_X_add_one_ne_zero :
    exercise_7_5_7_class (1, 1) ≠ 0 :=
  sorry

end Ch7

end

-- Canonical mathlib owners reused by Exercise 7.5.7, plus the source-facing bridge declarations.
#check @IsField
#check @Field.toIsField
#check @Polynomial.X
#check @Polynomial.C
#check @Ideal.span
#check @Ideal.Quotient.mk
#check @Ch7.exercise_7_5_7_ideal
#check @Ch7.exercise_7_5_7_class
#check @Ch7.exercise_7_5_7_mul_table
#check @Ch7.exercise_7_5_7_not_isField
#check @Ch7.exercise_7_5_7_X_mul_X_add_one_eq_zero
#check @Ch7.exercise_7_5_7_X_sq_eq_X
#check @Ch7.exercise_7_5_7_X_add_one_sq_eq_self
#check @Ch7.exercise_7_5_7_class_X_ne_zero
#check @Ch7.exercise_7_5_7_class_X_add_one_ne_zero
