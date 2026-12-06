/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.Module.LinearMap.End
public import Mathlib.Algebra.Algebra.Basic
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch18.Proposition_18_6_2

/-!
# Remark 18.6.2 (Shoup, §18.6): `L_F(V)` as a non-commutative `F`-algebra

Source (Shoup, *A Computational Introduction to Number Theory and Algebra*, §18.6). With
pointwise addition and scalar multiplication on `L_F(V) = Module.End F V`, and multiplication
given by composition, Theorem 18.6.1 makes `L_F(V)` satisfy the `F`-algebra laws of
Definition 16.1.1 (see `Mathlib.Algebra.Algebra.Defs`), with the identity map as multiplicative
identity. The one clause that fails in general is commutativity of multiplication: `L_F(V)` is
the algebra of endomorphisms, not of commuting endomorphisms. Mathlib accordingly provides
`Algebra F (Module.End F V)` but no `CommRing (Module.End F V)` instance.

This file records the two structural facts of the remark (scalar action as left multiplication
by the structure-map image, and the identity endomorphism as multiplicative unit) and names the
generic failure of commutativity.
-/

public section

namespace Module.End

universe u v

variable {F : Type u} {V : Type v} [Field F] [AddCommGroup V] [Module F V]

/-- Remark 18.6.2 (Shoup, §18.6). Scalar multiplication on `L_F(V) = Module.End F V` agrees
with multiplication by the image of the scalar under the structure map `F → Module.End F V`,
`c • τ = algebraMap F (Module.End F V) c * τ`. Together with the bilinearity and associativity
laws of Theorem 18.6.1, this is the compatibility required of an `F`-algebra. -/
theorem algebra_smul_eq_mul (c : F) (τ : Module.End F V) :
    c • τ = algebraMap F (Module.End F V) c * τ :=
  sorry

/-- Remark 18.6.2 (Shoup, §18.6). The identity map `LinearMap.id` is the multiplicative
identity of `L_F(V) = Module.End F V`; equivalently, the structure map sends `1` to the
identity endomorphism, `algebraMap F (Module.End F V) 1 = LinearMap.id`. -/
theorem algebraMap_one_eq_id :
    algebraMap F (Module.End F V) (1 : F) = LinearMap.id :=
  sorry

/-- Remark 18.6.2 (Shoup, §18.6). Unlike an `F`-algebra in the commutative sense, `L_F(V)`
does not have commutative multiplication in general: on `V = Fin 2 → F` the endomorphisms
`FinTwoEnd.shiftFirst` and `FinTwoEnd.coordProjection` of Proposition 18.6.2 fail to commute.
Hence `Module.End F V` is a genuinely non-commutative `F`-algebra, and no `CommRing
(Module.End F V)` instance exists in general. -/
theorem exists_mul_ne_mul : ∃ τ τ' : Module.End F (Fin 2 → F), τ * τ' ≠ τ' * τ :=
  FinTwoEnd.exists_comp_ne_comp F

end Module.End

end

-- Canonical-reuse block: mathlib owns `Module.End F V`, the multiplication-as-composition
-- identification, its multiplicative unit, and the algebra structure map.
#check Module.End.instAlgebra
#check Module.End.mul_eq_comp
#check Module.End.mul_apply
#check Module.End.one_eq_id
#check Algebra.smul_def
#check smul_mul_assoc
#check mul_smul_comm
#check fun (F : Type) (V : Type) [Field F] [AddCommGroup V] [Module F V] ↦
  (inferInstance : Algebra F (Module.End F V))
