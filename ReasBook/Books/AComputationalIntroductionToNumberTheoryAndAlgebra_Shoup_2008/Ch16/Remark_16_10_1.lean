/-
Authors: Yankun Wang
-/

module

public import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
public import Mathlib.Algebra.Algebra.Subalgebra.Lattice
public import Mathlib.RingTheory.Adjoin.Polynomial.Basic

/-!
# Remark 16.10.1: simple extensions as generated subfields and subrings

"A computational introduction to number theory and algebra", §16.6 (*General properties of
extension fields*): for an extension field `E` of `F` and `α ∈ E`, the field `F(α)` is the
smallest subfield of `E` containing `F` and `α`, while `F[α] = {g(α) : g ∈ F[X]}` is the
smallest subring of `E` containing `F` and `α` and a subring of `F(α)`. (The explicit
element description of `F(α)` is owned by Notation 16.10.1.)

Mathlib owns both objects: `F⟮α⟯ = IntermediateField.adjoin F {α}` is the generated
intermediate field, and `Algebra.adjoin F {α}` is the generated subalgebra (the smallest
`F`-subring, also equal to the range of `Polynomial.aeval α`).
-/

@[expose] public section

universe u

open Polynomial
open scoped IntermediateField

variable {F E : Type u} [Field F] [Field E] [Algebra F E]

/- Remark 16.10.1: `F(α)` is a subfield of `E` and the smallest subfield of `E` containing `F`
and `α`: `IntermediateField.adjoin_le_iff` expresses this minimality for an arbitrary set of
generators, and `IntermediateField.adjoin_simple_le_iff` specializes it to `F⟮α⟯` and `α`
(the element description of `F(α)` is owned by Notation 16.10.1). -/
#check @IntermediateField.adjoin_le_iff
#check @IntermediateField.adjoin_simple_le_iff

/- Remark 16.10.1: `F[α] = {g(α) : g ∈ F[X]}` is the range of `Polynomial.aeval α`; as a
subalgebra it is `Algebra.adjoin F {α}`, the smallest subring of `E` containing `F` and `α`
(`Algebra.adjoin_le_iff`), and `IntermediateField.algebra_adjoin_le_adjoin` shows it is a
subring of `F⟮α⟯`. -/
#check @Algebra.adjoin_singleton_eq_range_aeval
#check @Algebra.adjoin_le_iff
#check @IntermediateField.algebra_adjoin_le_adjoin
