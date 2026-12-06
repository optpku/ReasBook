/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch18.Remark_18_4_1

/-!
# Solving sparse linear systems (Shoup, Remark 18.4.2)

The remark lists the first case of §18.4 as the case where the linear endomorphism
`τ` is bijective. This file records that case as `InBijectiveCase` and bridges it to the
canonical predicate `Function.Bijective`; the full two-case partition remains in
`AnnihilatingPolynomial.InAlgorithmCase` (Remark 18.4.1).
-/

public section

namespace AnnihilatingPolynomial

universe u v

variable {F : Type u} {V : Type v} [Field F] [AddCommGroup V] [Module F V]

/-- **Remark 18.4.2** (Shoup, §18.4): the first case of §18.4 is where the linear
endomorphism `τ` is bijective; the parameter `δ` from the source equation `τ γ = δ` is carried
along but does not enter this case condition (hence the unused-variable warning). -/
noncomputable def InBijectiveCase (τ : V →ₗ[F] V) (δ : V) : Prop := Function.Bijective τ

/-- **Remark 18.4.2** (Shoup, §18.4): the first case label `InBijectiveCase τ δ` holds exactly
when `τ` is bijective. -/
theorem inBijectiveCase_iff (τ : V →ₗ[F] V) (δ : V) :
    InBijectiveCase τ δ ↔ Function.Bijective τ :=
  sorry

end AnnihilatingPolynomial

end
