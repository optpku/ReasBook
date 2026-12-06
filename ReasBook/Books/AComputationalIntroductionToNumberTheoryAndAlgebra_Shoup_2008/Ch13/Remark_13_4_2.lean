/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch13.Theorem_13_4_3

/-!
# Forward reference to bases and linear maps (Remark 13.4.2)

Shoup, §13.4 "Linear independence and bases", **Remark 13.4.2**: "The following theorem develops
an important connection between bases and linear maps."

The remark itself asserts no mathematical result: it points forward to Shoup's Theorem 13.16,
formalized in `Ch13/Theorem_13_4_3.lean`, whose three clauses are checked below at the faithful
level of an arbitrary basis `b : Module.Basis ι R M`, an arbitrary `R`-linear map `ρ`, and
`{ρ(α_i)}` read as `fun i ↦ ρ (b i)`.
-/

public section

universe u v

namespace Module.Basis

variable {R : Type u} {M : Type v} {M' : Type v} {ι : Type v}
variable [Ring R] [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module R M']

/-
Remark 13.4.2: this remark is a forward reference to Shoup's Theorem 13.16, checked below as the
three independent clauses of `Ch13.Theorem_13_4_3` for an arbitrary basis `b : Module.Basis ι R M`
and an arbitrary `ρ : M →ₗ[R] M'`, with `{ρ(α_i)}` read as `fun i ↦ ρ (b i)`.

(i) `ρ` is surjective if and only if `{ρ(α_i)}` spans `M'`.
-/
#check (surjective_iff_span_range_eq_top :
  ∀ (b : Module.Basis ι R M) (ρ : M →ₗ[R] M'),
    Function.Surjective ρ ↔ Submodule.span R (Set.range fun i ↦ ρ (b i)) = ⊤)

/-
(ii) `ρ` is injective if and only if `{ρ(α_i)}` is linearly independent.
-/
#check (injective_iff_linearIndependent :
  ∀ (b : Module.Basis ι R M) (ρ : M →ₗ[R] M'),
    Function.Injective ρ ↔ LinearIndependent R fun i ↦ ρ (b i))

/-
(iii) `ρ` is an isomorphism if and only if `{ρ(α_i)}` is a basis of `M'`.
-/
#check (bijective_iff_exists_map_basis :
  ∀ (b : Module.Basis ι R M) (ρ : M →ₗ[R] M'),
    (Function.Injective ρ ∧ Function.Surjective ρ) ↔
      ∃ b' : Module.Basis ι R M', ⇑b' = fun i ↦ ρ (b i))

end Module.Basis
