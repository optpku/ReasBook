/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch17.Definition_17_2_1
public import Mathlib.Algebra.Polynomial.Div

/-!
# Remark 17.2.2 (Shoup §17.3): the polynomial analogue of Theorem 4.1

Remark 17.2.2: the following (the polynomial Euclidean algorithm, Theorem 17.2) is the analogue
of Theorem 4.1 for the integers, and is based on the division-with-remainder property for
polynomials. The remark introduces no new object, so this file records it as a labeled canonical
`#check` block: polynomial division with remainder is owned by `Polynomial.divByMonic` and
`Polynomial.modByMonic` (`p /ₘ q` and `p %ₘ q`), and the remainder degree bound
`Polynomial.degree_modByMonic_lt` is the polynomial analogue of the integer remainder bound used
in Theorem 4.1.
-/

public section

open Polynomial

universe u

variable {F : Type u} [Field F]

-- Remark 17.2.2: division with remainder in `F[X]` underlies the polynomial version of Theorem 4.1.
#check (Polynomial.divByMonic (R := F))
#check (Polynomial.modByMonic (R := F))
#check (@Polynomial.degree_modByMonic_lt F _)

end
