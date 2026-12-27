/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch12.Theorem_12_46_Bound

@[expose] public noncomputable section
universe u v w
namespace NFLocal
set_option backward.isDefEq.respectTransparency false

open scoped Pointwise ValuativeRel WithZero
open ValuativeRel
variable {E : Type u} [Field E] {G : Type} [CommGroup G] [Fintype G] [MulSemiringAction G E]

open IsNonarchimedeanLocalField WithZero Multiplicative
variable [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
    (v : Valuation E ℤᵐ⁰) [v.Compatible]

set_option maxHeartbeats 1200000 in
lemma stable (F : Type v) [Field F] [Algebra F E] [IsGaloisGroup G F E]
    (hv : Function.Surjective v) (g : G) : g • (𝒪[E] : Subring E) = 𝒪[E] := by
  letI := IsGaloisGroup.finiteDimensional G F E
  obtain ⟨a,ha,ht⟩ := shallow F v hv
  have h (g : G) (x : E) (hx : x ∈ (𝒪[E] : Subring E)) : g • x ∈ (𝒪[E] : Subring E) := by
    let e := IsGaloisGroup.mulEquivAlgEquiv G F E g
    have he (x : E) : v x ≤ 1 ↔ x ∈ (𝒪[E] : Subring E) :=
      (v.vle_one_iff).symm.trans ((valuation E).vle_one_iff)
    exact (he _).mp (no_escape v _ ha ht e.toRingEquiv.toRingHom (e.commutes a) x ((he _).mpr hx))
  ext x
  rw [Subring.mem_pointwise_smul_iff_inv_smul_mem]
  exact ⟨fun hx => by simpa using h g _ hx,h g⁻¹ x⟩

def degreeVal : Eˣ →* Multiplicative ℤ where
  toFun x := ofAdd (WithZero.log (v x))
  map_one' := by simp
  map_mul' := by
    intro x y
    simp only [Units.val_mul,map_mul,WithZero.log_mul ((map_ne_zero v).mpr x.ne_zero)
      ((map_ne_zero v).mpr y.ne_zero),ofAdd_add]

lemma degree_surj (hv : Function.Surjective v) : Function.Surjective (degreeVal v) := by
  intro z
  obtain ⟨x,hx⟩ := hv (exp z.toAdd)
  refine ⟨Units.mk0 x (by intro he;rw [he,map_zero] at hx;exact exp_ne_zero hx.symm),?_⟩
  change ofAdd (WithZero.log (v x)) = z
  rw [hx,log_exp,ofAdd_toAdd]

def unitInc : 𝒪[E]ˣ →* Eˣ := Units.map (𝒪[E] : Subring E).subtype.toMonoidHom

lemma unitInj : Function.Injective (unitInc (E := E)) :=
  fun _ _ e => Units.ext (Subtype.ext (congrArg Units.val e))

set_option maxHeartbeats 1200000 in
lemma unitRange : (unitInc (E := E)).range = (degreeVal v).ker := by
  ext x
  rw [MonoidHom.mem_ker]
  change _ ↔ WithZero.log (v x) = 0
  have he (x : E) : v x ≤ 1 ↔ x ∈ (𝒪[E] : Subring E) :=
    (v.vle_one_iff).symm.trans ((valuation E).vle_one_iff)
  constructor
  · rintro ⟨u,rfl⟩
    have h₁ : v (unitInc u) ≤ 1 := (he _).mpr u.val.property
    have h₂ : v ((unitInc u : Eˣ) : E)⁻¹ ≤ 1 := by
      have h : v (unitInc u⁻¹) ≤ 1 := (he _).mpr u.inv.property
      simpa only [map_inv, Units.val_inv_eq_inv_val] using h
    rw [map_inv₀,inv_le_one₀ ((map_ne_zero v).mpr (unitInc u).ne_zero).bot_lt] at h₂
    rw [le_antisymm h₁ h₂,log_one]
  · intro hx
    have hv : v x = 1 := by rw [← exp_log ((map_ne_zero v).mpr x.ne_zero),hx,exp_zero]
    exact ⟨⟨⟨x,(he _).mp hv.le⟩,⟨(x:E)⁻¹,(he _).mp (by simp [hv])⟩,
      Subtype.ext (mul_inv_cancel₀ x.ne_zero),Subtype.ext (inv_mul_cancel₀ x.ne_zero)⟩,Units.ext rfl⟩

end NFLocal
