/-
Authors: Yankun Wang
-/

module

public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.FieldTheory.Finiteness

/-!
See Shoup, *A Computational Introduction to Number Theory and Algebra* (2008), PDF p. 533.

See Shoup, *A Computational Introduction to Number Theory and Algebra* (2008), PDF p. 533.




-/

public section

universe u v w

namespace Ch19.Theorem_19_3_2

/-- Theorem 19.3.2: finite extensions `E` and `E'` of the same degree over a finite field
`F` are isomorphic as `F`-algebras. The finiteness of the extensions is kept as a
hypothesis of the statement, even though it follows from finite degree over a finite
field, because it is part of the source's wording. -/
theorem finiteExtensions_algEquiv_of_finrank_eq {F : Type u} {E : Type v} {E' : Type w}
    [Field F] [Fintype F] [Field E] [Fintype E] [Algebra F E]
    [Field E'] [Fintype E'] [Algebra F E']
    (h : Module.finrank F E = Module.finrank F E') :
    Nonempty (E ≃ₐ[F] E') :=
  by
    have hc : Fintype.card E = Fintype.card E' := by
      rw [Module.card_eq_pow_finrank (K := F) (V := E),
        Module.card_eq_pow_finrank (K := F) (V := E'), h]
    let p : Polynomial F := Polynomial.X ^ Fintype.card E - Polynomial.X
    letI : Polynomial.IsSplittingField F E p := FiniteField.isSplittingField_sub E F
    letI : Polynomial.IsSplittingField F E' p := by
      change Polynomial.IsSplittingField F E'
        (Polynomial.X ^ Fintype.card E - Polynomial.X)
      rw [hc]
      exact FiniteField.isSplittingField_sub E' F
    exact ⟨(Polynomial.IsSplittingField.algEquiv E p).trans
      (Polynomial.IsSplittingField.algEquiv E' p).symm⟩

/-- Auxiliary bridge: finite extensions of equal degree over a finite field have equal
cardinality, since both equal `Fintype.card F ^ Module.finrank F E`. -/
theorem finiteExtensions_card_eq_of_finrank_eq {F : Type u} {E : Type v} {E' : Type w}
    [Field F] [Fintype F] [Field E] [Fintype E] [Algebra F E]
    [Field E'] [Fintype E'] [Algebra F E']
    (h : Module.finrank F E = Module.finrank F E') :
    Fintype.card E = Fintype.card E' :=
  by
    rw [Module.card_eq_pow_finrank (K := F) (V := E),
        Module.card_eq_pow_finrank (K := F) (V := E'), h]

end Ch19.Theorem_19_3_2
