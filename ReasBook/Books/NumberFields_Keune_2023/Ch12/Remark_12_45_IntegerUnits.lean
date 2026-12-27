/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import Mathlib.Algebra.Ring.Subring.Pointwise
public import Mathlib.NumberTheory.LocalField.Basic
public import Mathlib.RepresentationTheory.Rep.Basic

@[expose] public section

noncomputable section

open scoped Pointwise
open scoped ValuativeRel

universe u v

namespace LocalField

section RingAut

variable {E : Type u} {G : Type v} [Field E] [ValuativeRel E] [Group G] [MulSemiringAction G E]

def integerRingAut (hO : ∀ g : G, g • (𝒪[E] : Subring E) = 𝒪[E]) (g : G) :
    𝒪[E] ≃+* 𝒪[E] where
  toFun x := ⟨g • (x : E), by simpa only [hO] using Subring.smul_mem_pointwise_smul g (x:E) (𝒪[E] : Subring E) x.property⟩
  invFun x := ⟨g⁻¹ • (x : E), by simpa only [hO] using Subring.smul_mem_pointwise_smul g⁻¹ (x:E) (𝒪[E] : Subring E) x.property⟩
  left_inv x := Subtype.ext (inv_smul_smul g (x : E))
  right_inv x := Subtype.ext (smul_inv_smul g (x : E))
  map_add' x y := Subtype.ext (smul_add g (x : E) (y : E))
  map_mul' x y := Subtype.ext (smul_mul' g (x : E) (y : E))

/-- The restricted automorphism `integerRingAut hO g` acts on an element of `𝒪[E]` as `g` does on
`E`: its underlying element is `g • x`. -/
@[simp] theorem integerRingAut_apply (hO : ∀ g : G, g • (𝒪[E] : Subring E) = 𝒪[E]) (g : G)
    (x : 𝒪[E]) : ((integerRingAut hO g x : 𝒪[E]) : E) = g • (x : E) := rfl

end RingAut

section UnitsAction

variable {E : Type u} {G : Type v} [Field E] [ValuativeRel E] [Group G] [MulSemiringAction G E]

@[implicit_reducible]
def integerUnitsMulDistribMulAction (hO : ∀ g : G, g • (𝒪[E] : Subring E) = 𝒪[E]) :
    MulDistribMulAction G 𝒪[E]ˣ where
  smul g u := Units.map (integerRingAut hO g).toMonoidHom u
  one_smul u := Units.ext (Subtype.ext (one_smul G ((u : 𝒪[E]) : E)))
  mul_smul g h u := Units.ext (Subtype.ext (mul_smul g h ((u : 𝒪[E]) : E)))
  smul_one g := map_one (Units.map (integerRingAut hO g).toMonoidHom)
  smul_mul g u v := map_mul (Units.map (integerRingAut hO g).toMonoidHom) u v

/-- The action `integerUnitsMulDistribMulAction hO` on `𝒪[E]ˣ` is the action of `G` on `E` on
underlying elements: the underlying element of `g • u` is `g • ↑u`. -/
@[simp] theorem coe_integerUnits_smul (hO : ∀ g : G, g • (𝒪[E] : Subring E) = 𝒪[E]) (g : G)
    (u : 𝒪[E]ˣ) :
    (((integerUnitsMulDistribMulAction hO).smul g u : 𝒪[E]ˣ) : E) = g • ((u : 𝒪[E]) : E) := rfl

end UnitsAction

section UnitsRep

variable {E : Type u} {G : Type v} [Field E] [ValuativeRel E] [CommGroup G] [MulSemiringAction G E]

def integerUnitsRep (hO : ∀ g : G, g • (𝒪[E] : Subring E) = 𝒪[E]) : Rep ℤ G :=
  @Rep.ofMulDistribMulAction G 𝒪[E]ˣ _ _ (integerUnitsMulDistribMulAction hO)

/-- The representation `integerUnitsRep hO` acts by the action `integerUnitsMulDistribMulAction hO`
on `𝒪[E]ˣ`: on the underlying module `Additive 𝒪[E]ˣ` one has
`ρ g u = Additive.ofMul (g • u.toMul)`. -/
@[simp] theorem integerUnitsRep_ρ_apply_apply (hO : ∀ g : G, g • (𝒪[E] : Subring E) = 𝒪[E])
    (g : G) (u : Additive 𝒪[E]ˣ) :
    (integerUnitsRep hO).ρ g u =
      Additive.ofMul ((integerUnitsMulDistribMulAction hO).smul g u.toMul) := rfl

end UnitsRep

end LocalField
