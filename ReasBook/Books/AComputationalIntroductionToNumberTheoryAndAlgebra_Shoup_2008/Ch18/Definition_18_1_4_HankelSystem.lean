/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch18.Exercise_18_1_3_Hankel

/-!
# The Hankel system behind Definition 18.1.4 (Shoup, §18.1)

Statement of the numerical linear-algebra reduction used by Definition 18.1.4: Gaussian
elimination on the Hankel system `x * hankelMatrix Ψ m = hankelLastRow Ψ m` gives the trailing
coefficient row of the minimal polynomial of a linearly generated sequence `Ψ`.

The solution data `c` is an explicit function `Fin m → F` supplied to each declaration; only the
Prop-valued solution condition is recorded (`IsHankelSolution`); no witness is chosen internally.
-/

public section

open Polynomial Matrix

namespace GeneratingPolynomial

universe u

variable {F : Type u} [Field F]

/-- A row `c` is a solution of the Hankel system `x * hankelMatrix Ψ m = hankelLastRow Ψ m` of
order `m`. -/
def IsHankelSolution (Ψ : ℕ → F) (m : ℕ) (c : Fin m → F) : Prop :=
  vecMul c (hankelMatrix Ψ m) = hankelLastRow Ψ m

/-- Solution recognition for `IsHankelSolution`. -/
theorem isHankelSolution_iff {Ψ : ℕ → F} {m : ℕ} (c : Fin m → F) :
    IsHankelSolution Ψ m c ↔ vecMul c (hankelMatrix Ψ m) = hankelLastRow Ψ m :=
  sorry

/-- The solution `c` of the Hankel system is the source's row `(-c₀, …, -c_{m-1})` of the
minimal polynomial `φ`: `c = negativeCoeffRow φ m` whenever `φ` is the minimal polynomial of `Ψ`
of degree `m > 0`. -/
theorem IsHankelSolution.eq_neg_coeff {Ψ : ℕ → F} {φ : F[X]} {m : ℕ}
    (hφ : IsMinimalPolynomial Ψ φ) (hm : 0 < m) (hmdeg : m = φ.natDegree)
    {c : Fin m → F} (hc : IsHankelSolution Ψ m c) :
    c = negativeCoeffRow φ m :=
  sorry

end GeneratingPolynomial

end
