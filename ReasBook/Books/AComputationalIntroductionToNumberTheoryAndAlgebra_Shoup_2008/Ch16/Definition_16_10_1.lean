/-
Authors: Yankun Wang
-/

module

public import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
public import Mathlib.RingTheory.AdjoinRoot

/-!
# Definition 16.10.1: extension fields

"A computational introduction to number theory and algebra", §16.6 (*General properties of
extension fields*):

See Shoup, *A Computational Introduction to Number Theory and Algebra* (2008), PDF p. 458.







Mathlib owns the two halves of this blur: a subfield of `E` containing `F` is an
`IntermediateField F E`, and an extension field of `F` is a field `E` together with the natural
embedding `algebraMap F E` supplied by `[Algebra F E]`. The source example `F[X]/(f)` is the
canonical polynomial quotient, realized in mathlib as `AdjoinRoot f`, with the embedding
`AdjoinRoot.of f`.
-/

@[expose] public section

universe u

open Polynomial

namespace Ch16.Algebra

section

variable {F E : Type u} [Field F] [Field E] [Algebra F E]

/- A `Subfield E` containing the image of `F` and its associated `IntermediateField F E` carry
the same elements, and the two conversions are inverse. -/
#check (IntermediateField.mem_toSubfield :
  ∀ (S : IntermediateField F E) (y : E), y ∈ S.toSubfield ↔ y ∈ S)

#check (Subfield.toIntermediateField_toSubfield :
  ∀ (S : Subfield E) (h : ∀ x : F, algebraMap F E x ∈ S),
    (S.toIntermediateField h).toSubfield = S)

/- Every `IntermediateField F E` contains the image of the natural embedding `algebraMap F E`. -/
#check (IntermediateField.algebraMap_mem :
  ∀ (S : IntermediateField F E) (x : F), algebraMap F E x ∈ S)

/- The natural embedding `algebraMap F E` is injective, so elements of `F` may be identified with
their images in `E`. -/
#check (FaithfulSMul.algebraMap_injective (F) (E) :
  Function.Injective (algebraMap F E))

end

/- For `E = AdjoinRoot f`, the natural map `AdjoinRoot.of f : F → F[X]/(f)` is injective for
nonconstant `f` over a domain, so `F` is embedded in the quotient. -/
#check (AdjoinRoot.of.injective_of_degree_ne_zero :
  ∀ {F : Type} [CommRing F] [IsDomain F] {f : Polynomial F},
    f.degree ≠ 0 → Function.Injective (AdjoinRoot.of f))

/-- **Definition 16.10.1**: In the source example `E = F[X]/(f)` with `f` irreducible over a field
`F`, an element `y` of `AdjoinRoot f` lies in the base field
`⊥ = IntermediateField F (AdjoinRoot f)` exactly when it is the class
`[c]_f = AdjoinRoot.of f c` of a constant polynomial `C c`, i.e. when it is the image of some
`c : F` under the natural embedding. -/
theorem AdjoinRoot.mem_bot_iff_exists_of {F : Type u} [Field F] (f : Polynomial F)
    [Fact (Irreducible f)] (y : AdjoinRoot f) :
    y ∈ (⊥ : IntermediateField F (AdjoinRoot f)) ↔ ∃ c : F, AdjoinRoot.of f c = y := by
  simp [IntermediateField.mem_bot]

end Ch16.Algebra

end
