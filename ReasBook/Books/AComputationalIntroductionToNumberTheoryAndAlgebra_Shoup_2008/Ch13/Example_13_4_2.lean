/-
Authors: Yankun Wang
-/

module

public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.StdBasis

/-!
# Example 13.4.2: bases and non-bases of `ℤ^3`

Shoup, **Example 13.4.2** (printed as Example 13.28, Chapter 13, §13.4 "Linear independence and
bases"): besides the standard basis of the `ℤ`-module `ℤ^3`, the tuples `(1,1,1)`, `(0,1,0)`,
`(2,0,1)` form a basis, with the coordinate system (13.1) and explicit inverse coefficients. The
tuples `(1,1,1)`, `(0,1,0)`, `(1,0,1)` are linearly dependent, while `(1,0,12)`, `(0,1,30)`,
`(0,0,18)` are linearly independent over `ℤ` without spanning `ℤ^3`, yet are a basis of `ℚ^3`.

The concrete tuples are explicit data in `Fin 3 → ℤ`; basis, independence, and spanning are the
canonical mathlib predicates `Module.Basis`, `LinearIndependent`, and `Submodule.span`.
-/

open Finset

section

/-- The tuple `α₁ = (1,1,1)` of the source. -/
public def alphaOne : Fin 3 → ℤ := ![1, 1, 1]

/-- The tuple `α₂ = (0,1,0)` of the source. -/
public def alphaTwo : Fin 3 → ℤ := ![0, 1, 0]

/-- The tuple `α₃ = (2,0,1)` of the source. -/
public def alphaThree : Fin 3 → ℤ := ![2, 0, 1]

/-- The candidate basis family `α₁, α₂, α₃` of `ℤ^3`, indexed by `Fin 3`: the entry
`alphaFamily i j` is the `j`-th coordinate of the `i`-th tuple. -/
public def alphaFamily : Fin 3 → Fin 3 → ℤ :=
  ![alphaOne, alphaTwo, alphaThree]

/-- The dependent family `(1,1,1)`, `(0,1,0)`, `(1,0,1)` of `ℤ^3`, indexed by `Fin 3`. -/
public def dependentFamily : Fin 3 → Fin 3 → ℤ :=
  ![![1, 1, 1], ![0, 1, 0], ![1, 0, 1]]

/-- The family `(1,0,12)`, `(0,1,30)`, `(0,0,18)` of `ℤ^3`, indexed by `Fin 3`. -/
public def twelveThirtyEighteenFamily : Fin 3 → Fin 3 → ℤ :=
  ![![1, 0, 12], ![0, 1, 30], ![0, 0, 18]]

/-- Entry formula: `alphaFamily 0 j` is the `j`-th entry of `α₁ = (1,1,1)`. -/
public theorem alphaFamily_alphaOne (j : Fin 3) : alphaFamily 0 j = ![1, 1, 1] j :=
  sorry

/-- Entry formula: `alphaFamily 1 j` is the `j`-th entry of `α₂ = (0,1,0)`. -/
public theorem alphaFamily_alphaTwo (j : Fin 3) : alphaFamily 1 j = ![0, 1, 0] j :=
  sorry

/-- Entry formula: `alphaFamily 2 j` is the `j`-th entry of `α₃ = (2,0,1)`. -/
public theorem alphaFamily_alphaThree (j : Fin 3) : alphaFamily 2 j = ![2, 0, 1] j :=
  sorry

/-- Companion to the third family: `(1,0,1) = (1,1,1) - (0,1,0)`, the source's explicit linear
relation showing that `dependentFamily` is linearly dependent. -/
public theorem dependentFamily_relation : dependentFamily 2 = dependentFamily 0 - dependentFamily 1 :=
  sorry

/-- Example 13.4.2 (1): the standard basis of the `ℤ`-module `ℤ^3` is the family of tuples
`(1,0,0)`, `(0,1,0)`, `(0,0,1)`, i.e. the canonical basis `Pi.basisFun ℤ (Fin 3)`. -/
public theorem standardFamily_eq_vectors :
    (⇑(Pi.basisFun ℤ (Fin 3)) : Fin 3 → Fin 3 → ℤ) =
      ![![1, 0, 0], ![0, 1, 0], ![0, 0, 1]] :=
  sorry

/-- Example 13.4.2 (2): the tuples `α₁ = (1,1,1)`, `α₂ = (0,1,0)`, `α₃ = (2,0,1)` are
linearly independent over `ℤ`. -/
public theorem alphaFamily_linearIndependent : LinearIndependent ℤ alphaFamily :=
  sorry

/-- Example 13.4.2 (3): the tuples `α₁ = (1,1,1)`, `α₂ = (0,1,0)`, `α₃ = (2,0,1)` span the
`ℤ`-module `ℤ^3`, so together with independence they form a basis. -/
public theorem alphaFamily_span_eq_top : Submodule.span ℤ (Set.range alphaFamily) = ⊤ :=
  sorry

/-- Companion to statements (2) and (3): the family `α₁, α₂, α₃` is a bundled `ℤ`-basis of
`ℤ^3` whose underlying tuple family is exactly `alphaFamily`. -/
public theorem alphaFamily_hasBasis :
    ∃ b : Module.Basis (Fin 3) ℤ (Fin 3 → ℤ), ⇑b = alphaFamily :=
  sorry

/-- Example 13.4.2 (4): the coordinate system (13.1). For all integer
`c₁ c₂ c₃ d₁ d₂ d₃`, the tuple `(d₁,d₂,d₃)` equals `c₁ α₁ + c₂ α₂ + c₃ α₃` exactly when
`d₁ = c₁ + 2 c₃`, `d₂ = c₁ + c₂`, and `d₃ = c₁ + c₃`. -/
public theorem alphaFamily_repr_eq_iff (c d : Fin 3 → ℤ) :
    d = c 0 • alphaOne + c 1 • alphaTwo + c 2 • alphaThree ↔
      (d 0 = c 0 + 2 * c 2 ∧ d 1 = c 0 + c 1) ∧ d 2 = c 0 + c 2 :=
  sorry

/-- Example 13.4.2 (5): the explicit inverse coefficients from (13.1) span `ℤ^3`. For every
`(d₁,d₂,d₃)`, taking `c₁ = -d₁ + 2d₃`, `c₂ = d₁ + d₂ - 2d₃`, `c₃ = d₁ - d₃` gives
`c₁ α₁ + c₂ α₂ + c₃ α₃ = (d₁,d₂,d₃)`. -/
public theorem alphaFamily_coordinates (d : Fin 3 → ℤ) :
    (-d 0 + 2 * d 2) • alphaOne + (d 0 + d 1 - 2 * d 2) • alphaTwo +
        (d 0 - d 2) • alphaThree = d :=
  sorry

/-- Example 13.4.2 (6): the family `(1,1,1)`, `(0,1,0)`, `(1,0,1)` is linearly dependent, so it
is not a basis of the `ℤ`-module `ℤ^3`: the third tuple is the first minus the second. -/
public theorem dependentFamily_not_linearIndependent : ¬ LinearIndependent ℤ dependentFamily :=
  sorry

/-- Example 13.4.2 (7): the family `(1,1,1)`, `(0,1,0)`, `(1,0,1)` is not a basis of the
`ℤ`-module `ℤ^3`, since it fails to be linearly independent. -/
public theorem dependentFamily_not_basis :
    ¬ ∃ b : Module.Basis (Fin 3) ℤ (Fin 3 → ℤ), ⇑b = dependentFamily :=
  sorry

/-- Example 13.4.2 (8): the family `(1,0,12)`, `(0,1,30)`, `(0,0,18)` is linearly independent
over `ℤ`. -/
public theorem twelveThirtyEighteenFamily_linearIndependent :
    LinearIndependent ℤ twelveThirtyEighteenFamily :=
  sorry

/-- Example 13.4.2 (8): the family `(1,0,12)`, `(0,1,30)`, `(0,0,18)` does not span the
`ℤ`-module `ℤ^3`. -/
public theorem twelveThirtyEighteenFamily_span_ne_top :
    Submodule.span ℤ (Set.range twelveThirtyEighteenFamily) ≠ ⊤ :=
  sorry

/-- Companion to statement (8): the last component of any `ℤ`-linear combination of
`(1,0,12)`, `(0,1,30)`, `(0,0,18)` is divisible by `gcd 12 30 18 = 6`; equivalently, `6 ∣ y 2`
for every `y` in their `ℤ`-span. -/
public theorem twelveThirtyEighteenFamily_lastCoordinate_divisible (y : Fin 3 → ℤ)
    (hy : y ∈ Submodule.span ℤ (Set.range twelveThirtyEighteenFamily)) : 6 ∣ y 2 :=
  sorry

/-- Example 13.4.2 (8): the family `(1,0,12)`, `(0,1,30)`, `(0,0,18)` is a basis for the
`ℚ`-module `ℚ^3`, even though it does not span the `ℤ`-module `ℤ^3`. -/
public theorem twelveThirtyEighteenFamily_basis_over_rat :
    ∃ b : Module.Basis (Fin 3) ℚ (Fin 3 → ℚ),
      ⇑b = fun i j ↦ (twelveThirtyEighteenFamily i j : ℚ) :=
  sorry
end
