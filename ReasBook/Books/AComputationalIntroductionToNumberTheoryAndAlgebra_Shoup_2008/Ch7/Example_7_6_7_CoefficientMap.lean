/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.Polynomial.Eval.Coeff
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.RingTheory.ZMod

/-!
# Coefficientwise reduction of integer polynomials modulo `n`

The cast `a ↦ (a : ZMod n)` extends coefficientwise to a bundled ring homomorphism
`intModN n : ℤ[X] →+* (ZMod n)[X]`, whose underlying function is `Polynomial.map` of
`Int.castRingHom (ZMod n)`. The declarations below record the defining coefficient formula and the
compatibility of the map with the variable and constant polynomials, together with surjectivity.
-/

@[expose] public section

open Polynomial

namespace Ch7.Example_7_6_7

/-- The coefficientwise reduction map `ℤ[X] →+* (ZMod n)[X]`, sending `∑ᵢ aᵢXⁱ` to
`∑ᵢ (aᵢ : ZMod n) Xⁱ`. -/
noncomputable def intModN (n : ℕ) : Polynomial ℤ →+* Polynomial (ZMod n) :=
  Polynomial.mapRingHom (Int.castRingHom (ZMod n))

/-- The underlying function of `intModN n` is `Polynomial.map` of the cast `ℤ → ZMod n`. -/
theorem coe_intModN (n : ℕ) :
    ⇑(intModN n) = Polynomial.map (Int.castRingHom (ZMod n) : ℤ →+* ZMod n) :=
  Polynomial.coe_mapRingHom _

/-- The `m`-th coefficient of `intModN n g` is the reduction of the `m`-th coefficient of `g`. -/
theorem coeff_intModN (n : ℕ) (g : Polynomial ℤ) (m : ℕ) :
    (intModN n g).coeff m = (g.coeff m : ZMod n) := sorry

/-- The reduction map fixes the polynomial variable `X`. -/
theorem apply_X (n : ℕ) : intModN n Polynomial.X = Polynomial.X := sorry

/-- The reduction map sends the constant polynomial `C a` to `C (a : ZMod n)`. -/
theorem map_C (n : ℕ) (a : ℤ) :
    intModN n (Polynomial.C a) = Polynomial.C (a : ZMod n) := sorry

/-- The reduction map is surjective: every polynomial over `ZMod n` is the reduction of a polynomial
over `ℤ`. -/
theorem intModNSurjective (n : ℕ) : Function.Surjective (intModN n) := sorry

/-- Surjectivity of the coefficientwise reduction, as a canonical typeclass instance. -/
instance intModNSurjectiveRingHom (n : ℕ) : RingHomSurjective (intModN n) :=
  ⟨intModNSurjective n⟩

end Ch7.Example_7_6_7
