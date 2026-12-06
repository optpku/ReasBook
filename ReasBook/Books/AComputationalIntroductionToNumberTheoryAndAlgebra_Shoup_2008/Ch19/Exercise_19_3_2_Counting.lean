/-
Authors: Yankun Wang
-/

module

public import Mathlib.FieldTheory.Finiteness
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch19.Exercise_19_3_2_DegreeSets

/-!
# Counting elements of a finite extension by degree

For a finite extension `E/F` of degree `d` over a finite field `F` of cardinality `q`,
the set `degreeElement F E d` of elements of degree dividing `d` has at most `q ^ d`
elements, since each such element is a root of a monic irreducible polynomial over `F`
of degree dividing `d`. Together with `#E = q ^ d` this gives the count of non-exact
degree elements used in the half-density clause of Exercise 19.3.2.
-/

namespace Ch19

universe u v

/-- The set of elements of degree dividing `d` in a finite extension of degree `d` has
at most `q ^ d` elements. -/
public theorem degreeElement_card_le_pow (F : Type u) (E : Type v) [Field F] [Fintype F]
    [Field E] [Algebra F E] [FiniteDimensional F E] (q : ℕ) (hq : Fintype.card F = q) :
    Nat.card (degreeElement F E (Module.finrank F E)) ≤ q ^ Module.finrank F E :=
  sorry

/-- The full extension of degree `ℓ` over a finite field `F` of cardinality `q` has
exactly `q ^ ℓ` elements: `#E = #F ^ [E : F]`. -/
public theorem card_base_pow_degree (F : Type u) (E : Type v) [Field F] [Fintype F] [Field E]
    [Algebra F E] [FiniteDimensional F E] (q ℓ : ℕ) (hq : Fintype.card F = q)
    (hℓ : Module.finrank F E = ℓ) :
    Nat.card E = q ^ ℓ :=
  sorry

end Ch19
