/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch7.Definition_7_4_2_Multiplicity
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch7.Definition_7_4_2_Roots

/-!
# Definition 7.4.2: multiplicity and roots of a polynomial

Let `m_x(g)` be the exponent from Exercise 7.4.3, extended by `m_x(0) := ∞`. Then `x` is a
root of `g` of multiplicity `m_x(g)` when `m_x(g) > 0`, a simple root when `m_x(g) = 1`, and a
multiple root when `m_x(g) > 1`.

The `WithTop ℕ`-valued owner `Ch7.rootMultiplicity`, together with its root vocabulary, lives in
`Ch7.Definition_7_4_2_Multiplicity` and `Ch7.Definition_7_4_2_Roots` so that later
multiplicity statements can import it directly. Mathlib's finite owner is
`Polynomial.rootMultiplicity`; its zero polynomial value is `0`, so the bridge below always
passes to the finite `ℕ` value explicitly.
-/

public section

universe u

open Polynomial

namespace Ch7

variable {R : Type u} [CommRing R]

/-- Definition 7.4.2. For `g ∈ R[X]` and `x ∈ R` with `g ≠ 0`, the multiplicity `m_x(g)` from
Exercise 7.4.3 is the finite mathlib value `Polynomial.rootMultiplicity x g`, the extended
multiplicity being that value with its zero-polynomial convention `∞`. The root vocabulary
consists of `IsRootOfMultiplicity`, `IsSimpleRoot`, and `IsMultipleRoot`. -/
theorem definition_7_4_2_rootMultiplicity_ext {x : R} {g : R[X]} (hg : g ≠ 0) :
    Ch7.rootMultiplicity x g = (Polynomial.rootMultiplicity x g : WithTop ℕ) :=
  sorry

-- The canonical finite multiplicity used in the definition of `m_x(g)`.
#check Ch7.rootMultiplicity_eq_top_of_eq_zero
#check Polynomial.rootMultiplicity
-- The canonical root predicate underlying `x` is a root of `g`.
#check Polynomial.IsRoot
-- Root of positive multiplicity, simple root, and multiple root.
#check Ch7.IsRootOfMultiplicity
#check Ch7.IsSimpleRoot
#check Ch7.IsMultipleRoot

end Ch7

end
