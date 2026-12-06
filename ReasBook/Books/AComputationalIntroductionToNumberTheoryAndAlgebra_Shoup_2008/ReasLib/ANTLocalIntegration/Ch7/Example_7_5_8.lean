/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch7.Example_7_5_8_Table

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch7.Example_7_5_8_Entries

/-!
# Example 7.5.8: multiplication in `E = (ZMod 2)[X]/(X ^ 2 + X + 1)`

Shoup, Example 7.40 (carried under this item's label `Example 7.5.8`):

See Shoup, *A Computational Introduction to Number Theory and Algebra* (2008), PDF p. 206.




Multiplication is the canonical `CommRing` multiplication on `AdjoinRoot f`. The "multiply, then
reduce modulo `f`" recipe is the product normal form `Ch7.Example_7_5_8.reduceMul` in the flat
companion module `Ch7.Example_7_5_8_Table`, and the displayed table entries (including
`10 · 11 = 01`, `10 · 10 = 11`, `11 · 11 = 10`, and `01` acting as the identity) are the named
theorems of `Ch7.Example_7_5_8_Entries`.
-/

open Polynomial

public section

namespace Ch7

namespace Example_7_5_8

open Example_7_5_7

/-- **Example 7.5.8** (multiplication in `E`): computing a product means multiplying
representatives and reducing modulo `f := X ^ 2 + X + 1`; by the identity `X ^ 2 ≡ X + 1
(mod f)` one gets `10 · 11 = 01`. The product is commutative, `01` is its identity on both
sides, and the displayed four-by-four table has the entries `00` in the row and column of `00`,
`10 · 10 = 11`, `10 · 11 = 01`, `11 · 10 = 01`, and `11 · 11 = 10`. -/
theorem example_7_5_8 :
    Set.EqOn
        (fun p : (ZMod 2)[X] × (ZMod 2)[X] ↦
          AdjoinRoot.mk (X ^ 2 + X + 1 : (ZMod 2)[X]) (p.1 * p.2))
        (fun p : (ZMod 2)[X] × (ZMod 2)[X] ↦
          AdjoinRoot.mk (X ^ 2 + X + 1 : (ZMod 2)[X]) ((p.1 * p.2) %ₘ (X ^ 2 + X + 1)))
        Set.univ ∧
      {p : E × E | p.1 * p.2 = p.2 * p.1} = Set.univ ∧
      {p : E × E | e01 * p.1 = p.1 ∧ p.2 * e01 = p.2} = Set.univ :=
  sorry

end Example_7_5_8

end Ch7

end
