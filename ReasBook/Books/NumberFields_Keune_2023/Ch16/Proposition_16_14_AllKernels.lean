/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch16.Proposition_16_14_Compatible

@[expose] public noncomputable section
universe u v w
open scoped nonZeroDivisors WithZero
open IntermediateField Topology Filter Module IsLocalRing
namespace LocalField.NFNormOrder
set_option backward.isDefEq.respectTransparency false
local notation "v₀" => ValuativeRel.valuation
open scoped NumberField IsMulCommutative
open NumberField IsDedekindDomain NFGlobalize
variable (F : Type u) (E : Type v) [Field F] [Field E] [CharZero F]
    [Algebra F E] [FiniteDimensional F E] [IsAbelianGalois F E]

set_option maxHeartbeats 2000000 in
lemma padic_kernels (l : ℕ) [Fact l.Prime] [Algebra ℚ_[l] F] [FiniteDimensional ℚ_[l] F] :
    ∃ ρ : Fˣ →* Gal(E/F), Function.Surjective ρ ∧
      (∀ x, ρ x = 1 ↔ x ∈ Algebra.normGroup F E) ∧
      ∀ (J : IntermediateField F E) (x : Fˣ), ρ x ∈ J.fixingSubgroup ↔
        x ∈ Algebra.normGroup F J := by
  letI : CharZero E := charZero_of_injective_algebraMap (algebraMap F E).injective
  letI : Algebra ℚ_[l] E := ((algebraMap F E).comp (algebraMap ℚ_[l] F)).toAlgebra
  letI : IsScalarTower ℚ_[l] F E := .of_algebraMap_eq' rfl
  letI : FiniteDimensional ℚ_[l] E := .trans ℚ_[l] F E
  letI : NormedField F := spectralNorm.normedField ℚ_[l] F
  letI : NormedAlgebra ℚ_[l] F := spectralNorm.normedAlgebra ℚ_[l] F
  have gen (J : IntermediateField F E) : ∃ x : J, IsAlgebraic ℚ x ∧ ℚ_[l]⟮x⟯ = ⊤ := by
    letI : FiniteDimensional ℚ_[l] J := .trans ℚ_[l] F J
    exact algebraic_generator l J
  choose c hc hct using gen
  obtain ⟨a,ha,hat⟩ := algebraic_generator l F
  obtain ⟨b,hb,hbt⟩ := algebraic_generator l E
  obtain ⟨L,hfin,ha',hb',hc',h⟩ := all_orbits a b c ha hb hc
  letI : NumberField L := { to_charZero := inferInstance, to_finiteDimensional := hfin }
  obtain ⟨K,f,eG,hg,hfa,hf,hσ⟩ := fixed_model L h (act_injective L h hb' hbt) ha'
  letI : IsAbelianGalois K L :=
    { is_comm.comm x y := eG.symm.injective (by rw [map_mul,map_mul,mul_comm]) }
  exact compatible f L.val eG hf hσ a hfa hat b ⟨⟨_,hb'⟩,rfl⟩ hbt c
    (fun J => ⟨⟨_,hc' J⟩,rfl⟩) hct

lemma all_kernels [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] :
    ∃ ρ : Fˣ →* Gal(E/F), Function.Surjective ρ ∧
      (∀ x, ρ x = 1 ↔ x ∈ Algebra.normGroup F E) ∧
      ∀ (J : IntermediateField F E) (x : Fˣ), ρ x ∈ J.fixingSubgroup ↔
        x ∈ Algebra.normGroup F J := by
  obtain ⟨p,hp,a,_,fd⟩ := padic F
  exact padic_kernels F E p

end LocalField.NFNormOrder
