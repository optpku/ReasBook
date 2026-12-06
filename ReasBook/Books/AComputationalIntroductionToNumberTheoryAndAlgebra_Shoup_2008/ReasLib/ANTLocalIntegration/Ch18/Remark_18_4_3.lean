/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch18.Remark_18_4_1

/-!
# Solving sparse linear systems (Shoup, Remark 18.4.3)

Shoup (§18.4) records the second of the two cases in which an algorithm for the equation
`τ γ = δ` is presented: `τ` is not bijective, `δ = 0`, and a nonzero solution `γ` of (18.4)
is sought, i.e. a nonzero element of `LinearMap.ker τ`.

The case partition itself is owned by `AnnihilatingPolynomial.InAlgorithmCase`
(Remark 18.4.1), whose `nonzeroKernel` constructor records exactly this case. This file
provides the labelled introduction and extraction bridges for that branch. The bridge
between kernel membership and being a solution of `τ γ = 0` is already owned by
`AnnihilatingPolynomial.isSolution_iff_mem_ker` (Remark 18.4.1).
-/

public section

namespace AnnihilatingPolynomial

universe u v

variable {F : Type u} {V : Type v} [Field F] [AddCommGroup V] [Module F V]

/-- **Remark 18.4.3** (1) (Shoup, §18.4): the second case of §18.4 is the case where `τ` is not
bijective, `δ = 0`, and the equation `τ γ = 0` has a nonzero solution `γ`, equivalently
`LinearMap.ker τ` contains a nonzero element. These three source conditions yield
`InAlgorithmCase τ δ`. -/
theorem nonzeroKernelCase (τ : V →ₗ[F] V) (δ : V) (hτ : ¬ Function.Bijective τ) (hδ : δ = 0)
    (hγ : ∃ γ, γ ≠ 0 ∧ γ ∈ LinearMap.ker τ) : InAlgorithmCase τ δ :=
  sorry

/-- **Remark 18.4.3** (2) (Shoup, §18.4): in the second case, where `τ` is not bijective and a
nonzero element of `LinearMap.ker τ` is required, the right-hand side satisfies `δ = 0`. -/
theorem nonzeroKernelCase_delta_eq_zero (τ : V →ₗ[F] V) (δ : V) (h : InAlgorithmCase τ δ)
    (hτ : ¬ Function.Bijective τ) : δ = 0 :=
  sorry

/-- **Remark 18.4.3** (3) (Shoup, §18.4): the second case supplies a nonzero solution `γ` of
`τ γ = 0`, exhibited as a nonzero element of `LinearMap.ker τ`. -/
theorem nonzeroKernelCase_exists_ne_zero_mem_ker (τ : V →ₗ[F] V) (δ : V)
    (h : InAlgorithmCase τ δ) (hτ : ¬ Function.Bijective τ) :
    ∃ γ, γ ≠ 0 ∧ γ ∈ LinearMap.ker τ :=
  sorry

end AnnihilatingPolynomial

end
