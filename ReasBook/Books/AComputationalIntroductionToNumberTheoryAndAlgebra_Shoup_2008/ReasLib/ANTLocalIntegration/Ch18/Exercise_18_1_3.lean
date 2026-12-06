/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch18.Exercise_18_1_3_Hankel

/-!
# Exercise 18.1.3 (Shoup, Exercise 18.3): a Hankel-matrix characterization

For a scalar sequence `Ψ : ℕ → F` with minimal polynomial `φ = ∑_{j ≤ m} cⱼ Xʲ`, `m > 0`,
`c_m = 1`, the `m × m` Hankel matrix `A i j = Ψ (i + j)` and the row `w j = Ψ (m + j)` admit the
unique solution `v j = -c_j` of `v A = w`. The explicit data and the row-independence,
injectivity and uniqueness statements live in `Ch18/Exercise_18_1_3_Hankel.lean`; the verbatim
label is carried by the source-facing uniqueness theorem below.
-/

public section

open Polynomial

namespace GeneratingPolynomial

universe u

variable {F : Type u} [Field F]

/-- **Exercise 18.1.3** (Shoup, Exercise 18.3). Let `Ψ : ℕ → F` be a sequence with minimal
polynomial `φ` of degree `m > 0`. Then `v = negativeCoeffRow φ m` is the unique solution of
`v *ᵥ hankelMatrix Ψ m = hankelLastRow Ψ m`: any `x : Fin m → F` with
`Matrix.vecMul x (hankelMatrix Ψ m) = hankelLastRow Ψ m` equals `v`. -/
lemma negativeCoeffRow_unique {Ψ : ℕ → F} {φ : F[X]} {m : ℕ}
    (hφ : IsMinimalPolynomial Ψ φ) (hm : 0 < m) (hmdeg : m = φ.natDegree)
    {x : Fin m → F} (hx : Matrix.vecMul x (hankelMatrix Ψ m) = hankelLastRow Ψ m) :
    x = negativeCoeffRow φ m :=
  sorry

/-- The source equation `v *ᵥ hankelMatrix Ψ m = hankelLastRow Ψ m` has exactly one solution:
`negativeCoeffRow φ m` is a solution, and every solution equals it. -/
theorem existsUnique_vecMul_hankel {Ψ : ℕ → F} {φ : F[X]} {m : ℕ}
    (hφ : IsMinimalPolynomial Ψ φ) (hm : 0 < m) (hmdeg : m = φ.natDegree) :
    ∃! x : Fin m → F, Matrix.vecMul x (hankelMatrix Ψ m) = hankelLastRow Ψ m :=
  sorry

end GeneratingPolynomial

end
