/-
Authors: Yankun Wang
-/

module
public import Mathlib.RingTheory.Polynomial.GaussLemma
@[expose] public section
open Polynomial
namespace ANTLocal.Ch16
theorem irreducible_polynomial_divides_product
    {D : Type*} [CommRing D] [IsDomain D] [UniqueFactorizationMonoid D]
    (f g h : D[X]) (hf : 0 < f.degree) (hirr : Irreducible f) (hdvd : f ∣ g * h) :
    f ∣ g ∨ f ∣ h := by
      exact hirr.prime.dvd_mul.mp hdvd
end ANTLocal.Ch16
