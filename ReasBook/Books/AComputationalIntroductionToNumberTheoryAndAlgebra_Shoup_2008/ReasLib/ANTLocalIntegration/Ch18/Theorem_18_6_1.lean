/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.Module.LinearMap.End
public import Mathlib.Algebra.Algebra.Basic

/-!
# Theorem 18.6.1 (Shoup, §18.6): the algebra laws of `L_F(V)`

Source (Shoup, *A Computational Introduction to Number Theory and Algebra*, §18.6 "The algebra
of linear transformations"). Let `F` be a field, `V` an `F`-vector space, and
`L_F(V) = Hom_F(V, V)` the set of `F`-linear endomorphisms of `V`. Under pointwise addition
and scalar multiplication, with multiplication defined by composition `∘`, the theorem
records the compatibility laws making `L_F(V)` into an (associative, non-commutative)
`F`-algebra:

(i) `τ ∘ (τ' + τ'') = τ ∘ τ' + τ ∘ τ''`;
(ii) `(τ' + τ'') ∘ τ = τ' ∘ τ + τ'' ∘ τ`;
(iii) `(c τ) ∘ τ' = c (τ ∘ τ') = τ ∘ (c τ')`.

Mathlib already owns the exact object `Module.End F V = V →ₗ[F] V`, whose multiplication is
composition (`Module.End.mul_eq_comp`), together with the `Algebra F (Module.End F V)`
instance (`Module.End.instAlgebra`). The three clauses are therefore the canonical
distributivity/compatibility laws at that owner, so this file states them as atomic labeled
bridges and records the source's concluding `F`-algebra structure through a canonical-reuse
block.
-/

public section

namespace Module.End

universe u v

variable {F : Type u} {V : Type v} [Field F] [AddCommGroup V] [Module F V]

/-- Theorem 18.6.1 (i) (Shoup, §18.6). For all `τ τ' τ'' ∈ L_F(V)`,
`τ ∘ (τ' + τ'') = τ ∘ τ' + τ ∘ τ''`, i.e. composition of `F`-linear endomorphisms is
left-distributive over pointwise addition. This is the canonical `mul_add`/`left_distrib` law
on the endomorphism algebra `Module.End F V`. -/
theorem comp_add (τ τ' τ'' : Module.End F V) : τ * (τ' + τ'') = τ * τ' + τ * τ'' :=
  sorry

/-- Theorem 18.6.1 (ii) (Shoup, §18.6). For all `τ τ' τ'' ∈ L_F(V)`,
`(τ' + τ'') ∘ τ = τ' ∘ τ + τ'' ∘ τ`, i.e. composition of `F`-linear endomorphisms is
right-distributive over pointwise addition. This is the canonical `add_mul`/`right_distrib` law
on the endomorphism algebra `Module.End F V`. -/
theorem add_comp (τ τ' τ'' : Module.End F V) : (τ' + τ'') * τ = τ' * τ + τ'' * τ :=
  sorry

/-- Theorem 18.6.1 (iii) (Shoup, §18.6), left direction: `(c τ) ∘ τ' = c (τ ∘ τ')`, i.e.
`(c • τ) * τ' = c • (τ * τ')` in `Module.End F V`. This is the canonical `smul_mul_assoc`
law on the `F`-algebra `Module.End F V`. -/
theorem smul_comp_left (c : F) (τ τ' : Module.End F V) : (c • τ) * τ' = c • (τ * τ') :=
  sorry

/-- Theorem 18.6.1 (iii) (Shoup, §18.6), right direction: `τ ∘ (c τ') = c (τ ∘ τ')`, i.e.
`τ * (c • τ') = c • (τ * τ')` in `Module.End F V`. This is the canonical `mul_smul_comm`
law on the `F`-algebra `Module.End F V`. -/
theorem smul_comp_right (c : F) (τ τ' : Module.End F V) : τ * (c • τ') = c • (τ * τ') :=
  sorry

end Module.End

end

-- Canonical-reuse block: mathlib owns the endomorphism algebra `Module.End F V`, the
-- multiplication-as-composition identification, and the source's three clauses together
-- with the concluding `F`-algebra structure `Algebra F (Module.End F V)`.
#check Module.End.mul_eq_comp
#check Module.End.instAlgebra
#check LinearMap.comp_add
#check LinearMap.add_comp
#check smul_mul_assoc
#check mul_smul_comm
#check fun (F : Type) (V : Type) [Field F] [AddCommGroup V] [Module F V] ↦
  (inferInstance : Algebra F (Module.End F V))
