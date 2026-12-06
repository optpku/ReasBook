/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch17.Definition_17_2_1

/-!
# Remark 17.2.1 (Shoup §17.3): the section's ambient setting

Remark 17.2.1: in this section, `F` denotes a field, and we consider the computation of greatest
common divisors in `F[X]`. The remark introduces no new object: greatest common divisors of
polynomials over a field are owned by the gcd structure of the Euclidean domain `Polynomial F`.
This file therefore records the ambient setup as a labeled canonical `#check` block.
-/

public section

open Polynomial

universe u

variable {F : Type u} [Field F]

-- Remark 17.2.1: `F` is a field and `F[X]` is the ambient polynomial ring.
#check (Polynomial F)
#check (inferInstance : Field F)
-- Remark 17.2.1: greatest common divisors are computed in the Euclidean domain `F[X]`.
#check (@gcd (Polynomial F) _)

end
