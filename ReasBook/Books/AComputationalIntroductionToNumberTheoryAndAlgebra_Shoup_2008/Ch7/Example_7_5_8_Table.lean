/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch7.Example_7_5_7_Addition

/-!
# Multiplication normal forms in `E = (ZMod 2)[X]/(X ^ 2 + X + 1)`

Primitive product API for Shoup's Example 7.40 (carried under this item's label `Example 7.5.8`).
The source computes multiplication in `E` by "multiplying two polynomials and then reducing modulo
`f`", where `f := X ^ 2 + X + 1`. No second multiplication operation is introduced: multiplication
is the canonical `CommRing` multiplication on `AdjoinRoot f`, and the source recipe is the
statement that `mk f` is a ring homomorphism (`AdjoinRoot.mk_mul`), so the residue class of a
product is the product of the residue classes.

The identity `X ^ 2 ≡ X + 1 (mod f)` is recorded as `reduceX_sq`, and the general recipe is
`reduceMul`: reducing a chosen representative product gives the same class. The full
multiplication table of the four named elements is read through `bits`, the `(coeff 0, coeff 1)`
pair of the canonical degree-`< 2` representative of `Ch7.Example_7_5_7`, so that `bits` is
`Ch7.Example_7_5_7.bitsFun` (the bundle map of `toProd`) and the table law below is the source's
16 displayed entries in a single reusable form.
-/

open Polynomial

public section

namespace Ch7

namespace Example_7_5_8

open Example_7_5_7

/-- Product normal form: any product in `E` is obtained by reducing any chosen representative
product modulo `f`, where "reduce modulo `f`" means the remainder `%ₘ f`. -/
theorem reduceMul {g h : (ZMod 2)[X]} :
    AdjoinRoot.mk (X ^ 2 + X + 1 : (ZMod 2)[X]) (g * h) =
      AdjoinRoot.mk (X ^ 2 + X + 1 : (ZMod 2)[X]) ((g * h) %ₘ (X ^ 2 + X + 1)) :=
  sorry

/-- The reduction identity `X ^ 2 ≡ X + 1 (mod f)`: the classes of `X ^ 2` and `X + 1` in `E`
coincide. -/
theorem reduceX_sq :
    AdjoinRoot.mk (X ^ 2 + X + 1 : (ZMod 2)[X]) (X ^ 2) =
      AdjoinRoot.mk (X ^ 2 + X + 1 : (ZMod 2)[X]) (X + 1) :=
  sorry

/-- The bit-pair normal form of an element of `E`: the `(coeff 0, coeff 1)` pair of its canonical
degree-`< 2` representative. This is `Ch7.Example_7_5_7.bitsFun`, the map underlying `toProd`. -/
noncomputable def bits : E → ZMod 2 × ZMod 2 :=
  Example_7_5_7.bitsFun

/-- Multiplication below the basis: the reduction identity `X ^ 2 ≡ X + 1` is exactly
`bits e10 + bits e01` at the level of degree-`< 2` remainders, i.e. `f ∣ X ^ 2 - (X + 1)`. -/
theorem dvd_X_sq_sub :
    (X ^ 2 + X + 1 : (ZMod 2)[X]) ∣ X ^ 2 - (X + 1) :=
  sorry

/-- The degree-`< 2` remainder of a product is the product of the degree-`< 2` remainders reduced
again, the coefficient version of the source's "multiply, then reduce modulo `f`". -/
theorem modByMonic_mul (g h : (ZMod 2)[X]) :
    (g * h) %ₘ (X ^ 2 + X + 1) =
      ((g %ₘ (X ^ 2 + X + 1)) * (h %ₘ (X ^ 2 + X + 1))) %ₘ (X ^ 2 + X + 1) :=
  sorry

/-- The product normal form in coefficient form: the canonical degree-`< 2` representative of the
product of the residue classes of `g` and `h` is the single reduction `(g * h) %ₘ f` of their
representative product, the source's "multiply, then reduce modulo `f`" recipe. -/
theorem modreps_mul (g h : (ZMod 2)[X]) :
    AdjoinRoot.modByMonicHom f_monic (AdjoinRoot.mk f (g * h)) = (g * h) %ₘ f :=
  sorry

end Example_7_5_8

end Ch7

end
