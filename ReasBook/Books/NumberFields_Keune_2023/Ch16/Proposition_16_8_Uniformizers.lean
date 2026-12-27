/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch16.Proposition_16_8_Compositum

@[expose] public noncomputable section
universe u v w
open scoped nonZeroDivisors WithZero
open IntermediateField Topology Filter Module IsLocalRing
namespace LocalField.NFArtin
set_option backward.isDefEq.respectTransparency false
local notation "v₀" => ValuativeRel.valuation

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]

set_option maxHeartbeats 2000000 in
lemma uniformizer (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] : ∃ π : Fˣ, valuation F π = 1 := by
  let e := IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt F
  obtain ⟨x,hx⟩ := ValuativeRel.valuation_surjective
    (e.symm (WithZero.exp (-1 : ℤ)))
  have h0 : x ≠ 0 := by
    intro h
    rw [h,map_zero] at hx
    exact (by simp : e.symm (WithZero.exp (-1 : ℤ)) ≠ 0) hx.symm
  refine ⟨Units.mk0 x h0,?_⟩
  change -WithZero.log (e (v₀ F x)) = 1
  rw [hx,e.apply_symm_apply,WithZero.log_exp,neg_neg]

lemma valuation_zpow (x : Fˣ) (z : ℤ) : valuation F (x ^ z) = z * valuation F x := by
  simp only [valuation,Units.val_zpow_eq_zpow_val,map_zpow₀,WithZero.log_zpow,
    zsmul_eq_mul,Int.cast_id,mul_neg]

lemma ext_on_uniformizers {G : Type*} [Group G] (f g : Fˣ →* G)
    (h : ∀ π : Fˣ, valuation F π = 1 → f π = g π) : f = g := by
  obtain ⟨π,hπ⟩ := uniformizer F
  apply MonoidHom.ext
  intro a
  have h1 : valuation F (a * π ^ (1 - valuation F a)) = 1 := by
    rw [valuation_mul,valuation_zpow,hπ,mul_one]
    omega
  have he := h _ h1
  rw [map_mul,map_mul,map_zpow,map_zpow,h π hπ] at he
  exact mul_right_cancel he

/-- Restriction to an embedded normal extension, with the copy of the
subfield identified by the specified embedding. -/
def restrictAlong {K L : Type v} [Field K] [Field L] [Algebra F K] [Algebra F L]
    [Normal F K] (i : K →ₐ[F] L) : Gal(L/F) →* Gal(K/F) :=
  letI : Algebra K L := i.toRingHom.toAlgebra
  letI : IsScalarTower F K L := .of_algebraMap_eq' i.comp_algebraMap.symm
  AlgEquiv.restrictNormalHom K

lemma restrictAlong_commutes {K L : Type v} [Field K] [Field L] [Algebra F K] [Algebra F L]
    [Normal F K] (i : K →ₐ[F] L) (σ : Gal(L/F)) (x : K) :
    i (restrictAlong i σ x) = σ (i x) := by
  letI : Algebra K L := i.toRingHom.toAlgebra
  letI : IsScalarTower F K L := .of_algebraMap_eq' i.comp_algebraMap.symm
  exact σ.restrictNormal_commutes K x

end LocalField.NFArtin
