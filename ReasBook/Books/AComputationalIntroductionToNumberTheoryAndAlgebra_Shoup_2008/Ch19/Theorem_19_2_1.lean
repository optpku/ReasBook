/-
Authors: Yankun Wang
-/

module

public import Mathlib.FieldTheory.Finite.Basic

public section

/-!
# Theorem 19.2.1: every element of a finite field is fixed by the cardinal power

The source passage (labeled there as Theorem 19.5) works under the setup fixed
earlier in 19.2: `F` is a finite field of cardinality `q`, and asserts `a ^ q = a`
for every `a ∈ F`. The statement is the canonical mathlib fact
`FiniteField.pow_card`, restated with the finite-field context of the section.
-/

/-
Theorem 19.2.1 (called Theorem 19.5 in the source passage): for the finite
field `F` of cardinality `q = Fintype.card F`, every `a ∈ F` satisfies
`a ^ q = a`. This is the canonical mathlib fact `FiniteField.pow_card`.
-/
#check (FiniteField.pow_card :
  ∀ {K : Type*} [GroupWithZero K] [Fintype K] (a : K), a ^ Fintype.card K = a)
