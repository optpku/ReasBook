/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch13.Theorem_13_3_8
public import Mathlib.Algebra.Module.LinearMap.End

/-!
# Definition 18.6.1: the space of linear transformations

For a field `F` and an `F`-vector space `V`, Shoup denotes by `L_F(V)` the set of all
`F`-linear maps `V → V`; thus `L_F(V) = Hom_F(V, V)`, and it is an `F`-vector space under
pointwise addition and scalar multiplication. Its elements are called linear transformations.

In Lean the canonical owner is mathlib's bundled endomorphism module `Module.End F V`, i.e.
`V →ₗ[F] V`, together with the inherited `Module F (Module.End F V)` instance. The pointwise
laws are the `LinearMap.*_apply` lemmas. The `Hom_F(V, V)`-as-subspace-of-`(V → V)` reading
is owned by the project's `LinearMap.linearMapSubmodule` from Theorem 13.3.8; the bridges below
identify its carrier with the set of bundled endomorphisms.
-/

public section

universe u v

variable {F : Type u} {V : Type v} [Field F] [AddCommGroup V] [Module F V]

namespace LinearMap

/-- Definition 18.6.1: the carrier of the submodule `Hom_F(V, V) ⊆ (V → V)` is exactly the
range of the coercion from bundled endomorphisms `Module.End F V` to functions `V → V`. -/
theorem linearMapSubmoduleEnd_carrier_eq_range :
    (linearMapSubmodule : Submodule F (V → V)).carrier =
      Set.range (fun f : Module.End F V ↦ (f : V → V)) :=
  sorry

/-- Definition 18.6.1: an endomorphism `σ` of the subspace presentation `Hom_F(V, V)` has the
same underlying function after passing to the bundled endomorphism `Module.End F V` through the
project's canonical linear equivalence `linearMapSubmoduleEquiv`. -/
theorem linearMapSubmoduleEnd_coe
    (σ : (linearMapSubmodule : Submodule F (V → V))) :
    ((linearMapSubmoduleEquiv σ : Module.End F V) : V → V) = (σ : V → V) :=
  sorry

end LinearMap

/- Definition 18.6.1: `L_F(V) = Hom_F(V, V)` is the canonical `F`-vector space of linear
transformations `Module.End F V`, with pointwise addition and scalar multiplication. -/
#check Module.End F V
#check (inferInstance : Module F (Module.End F V))
#check @LinearMap.add_apply
#check @LinearMap.smul_apply
#check @LinearMap.zero_apply
#check @LinearMap.id
#check @LinearMap.comp
#check ((LinearMap.linearMapSubmodule : Submodule F (V → V)))
#check @LinearMap.mem_linearMapSubmodule_iff
