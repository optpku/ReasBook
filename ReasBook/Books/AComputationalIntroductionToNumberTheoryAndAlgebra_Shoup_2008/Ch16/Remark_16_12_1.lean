/-
Authors: Yankun Wang
-/

module

public import Mathlib.RingTheory.PowerSeries.Basic

/-!
# Remark 16.12.1: formal power series

Source (Shoup, §16.8). "We discuss generalizations of polynomials that allow an infinite number
of nonzero coefficients. Although we are mainly interested in the case where the coefficients
come from a field `F`, we develop the basic theory for general rings `R`."

Translation. The remark asserts no theorem by itself; it introduces the formal power series ring
`R⟦X⟧`, whose elements are coefficient families `ℕ → R` that may be nonzero infinitely often,
with addition and multiplication given by the same finite-sum rules as for polynomials. Mathlib
already owns this notion as `PowerSeries R`, and the surrounding text's statement that `R⟦X⟧`
is a ring containing `R[X]` as a subring is the canonical `Ring`/`CommRing` instance together
with the injective embedding `Polynomial.toPowerSeries`. No new owner is introduced; the remark
is recorded as a labeled `#check` block. Formal power series are not identified with functions.
-/

open PowerSeries

variable {R : Type u} [CommRing R]

/- Remark 16.12.1: the coefficient-sequence carrier of formal power series. -/
#check @PowerSeries
#check (R⟦X⟧ : Type u)

/- Remark 16.12.1: `R⟦X⟧` is a ring for general coefficient rings `R`, via the canonical
`CommRing` and `Ring` instances found by typeclass inference at the `PowerSeries` layer. -/
#check (inferInstance : CommRing (PowerSeries R))
#check (inferInstance : Ring (PowerSeries R))

/- Remark 16.12.1: polynomials embed in `R⟦X⟧`, giving `R[X]` as a subring. -/
#check @Polynomial.toPowerSeries
#check @Polynomial.coe_injective
#check @PowerSeries.algebraPolynomial

/- Remark 16.12.1: multiplication follows the finite-sum rule of polynomials. -/
#check @PowerSeries.coeff_mul
