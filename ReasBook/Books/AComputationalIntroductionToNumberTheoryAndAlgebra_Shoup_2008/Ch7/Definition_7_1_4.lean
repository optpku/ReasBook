/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.Star.Basic
public import Mathlib.Data.Complex.Basic

/-!
# Complex conjugation

Complex conjugation sends `α = a + bi` to `a - bi`; it is both additive and
multiplicative.
-/

open scoped ComplexConjugate

public section

/- Definition 7.1.4: complex conjugation sends `α = a + bi` to `a - bi`; it is additive
`conj (α + α') = conj α + conj α'` and multiplicative `conj (α * α') = conj α * conj α'`. -/
#check (starRingEnd ℂ : ℂ →+* ℂ)
#check (Complex.conj_re : ∀ z : ℂ, (conj z).re = z.re)
#check (Complex.conj_im : ∀ z : ℂ, (conj z).im = -z.im)
#check ((starRingEnd ℂ).map_add : ∀ α α' : ℂ, conj (α + α') = conj α + conj α')
#check ((starRingEnd ℂ).map_mul : ∀ α α' : ℂ, conj (α * α') = conj α * conj α')
