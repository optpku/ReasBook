/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.Module.Equiv.Basic
public import Mathlib.Algebra.Module.NatInt
public import Mathlib.Algebra.Module.Submodule.Ker

/-!
# Example 13.3.10: additive group homomorphisms are `ℤ`-linear

Example 13.3.10: let `G` and `G'` be abelian groups. By Example 13.1.6, `G` and `G'`
carry the canonical `ℤ`-module structures `AddCommGroup.toIntModule`, and every additive
group homomorphism `ρ : G →+ G'` is also a `ℤ`-linear map.
Mathlib owns the associated bundled `ℤ`-linear map as `AddMonoidHom.toIntLinearMap`,
which preserves the underlying function of `ρ`.

The source's later reference to Theorem 6.19 (kernels, injectivity) is explanatory
motivation for the following material and carries no separate assertion here.
-/

universe u

-- Example 13.3.10. Every additive homomorphism `ρ : G →+ G'` of abelian groups yields
-- a `ℤ`-linear map `ρ.toIntLinearMap : G →ₗ[ℤ] G'`.
#check @AddMonoidHom.toIntLinearMap

-- Example 13.3.10. The `ℤ`-linear map has the same underlying function as `ρ`.
#check @AddMonoidHom.coe_toIntLinearMap

-- Example 13.3.10. Additive homomorphisms between abelian groups correspond exactly to
-- `ℤ`-linear maps.
#check @addMonoidHomLequivInt
#check @addMonoidHomLequivInt_apply

-- Example 13.3.10. The scalar action of the canonical `ℤ`-module structure is the
-- usual integer multiple map: `(n : ℤ) • x = n • x`.
#check @Int.cast_smul_eq_zsmul

/-- The following paragraph's kernel criterion, for a linear map of R-modules. -/
public theorem moduleMap_injective_iff_ker_bot {R M N : Type*} [CommRing R]
    [AddCommGroup M] [AddCommGroup N] [Module R M] [Module R N] (f : M →ₗ[R] N) :
    Function.Injective f ↔ LinearMap.ker f = ⊥ := by sorry
