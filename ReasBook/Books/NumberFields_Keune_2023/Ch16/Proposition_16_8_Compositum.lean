/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch16.Proposition_16_8_TestLayer
public import Mathlib.FieldTheory.Galois.GaloisClosure
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

@[expose] public noncomputable section
universe u v w
open scoped nonZeroDivisors WithZero
open IntermediateField Topology Filter Module IsLocalRing
namespace LocalField.NFArtin
set_option backward.isDefEq.respectTransparency false
local notation "v₀" => ValuativeRel.valuation

open scoped IsMulCommutative
variable {F : Type u} {E : Type v} {Ω : Type w} [Field F] [Field E] [Field Ω]
    [Algebra F E] [Algebra F Ω]

lemma commute_image [IsAbelianGalois F E] (i : E →ₐ[F] Ω) (σ τ : Gal(Ω/F)) (x : E) :
    (σ * τ) (i x) = (τ * σ) (i x) := by
  letI : Algebra E Ω := i.toRingHom.toAlgebra
  letI : IsScalarTower F E Ω := .of_algebraMap_eq' i.comp_algebraMap.symm
  let ρ : Gal(Ω/F) →* Gal(E/F) := AlgEquiv.restrictNormalHom E
  have h (g : Gal(Ω/F)) : i (ρ g x) = g (i x) := g.restrictNormal_commutes E x
  rw [← h,← h (τ * σ), map_mul,map_mul,mul_comm (ρ σ)]

set_option maxHeartbeats 2000000 in
/-- The compositum is abelian because restrictions to the two subfields
commute and jointly determine an automorphism. -/
lemma abelian_sup (K L : IntermediateField F Ω) [IsAbelianGalois F K] [IsAbelianGalois F L] :
    IsAbelianGalois F (K ⊔ L : IntermediateField F Ω) := by
  let T := K ⊔ L
  refine { is_comm.comm := ?_ }
  intro σ τ
  let S : IntermediateField F T :=
    { AlgHom.equalizer (σ*τ).toAlgHom (τ*σ).toAlgHom with
      inv_mem' := by
        intro x hx
        change (σ * τ) x = (τ * σ) x at hx
        change (σ * τ) x⁻¹ = (τ * σ) x⁻¹
        rw [map_inv₀,map_inv₀,hx] }
  have ht : T ≤ S.map T.val := by
    refine sup_le ?_ ?_
    · intro x hx
      let i : K →ₐ[F] T := IntermediateField.inclusion le_sup_left
      exact ⟨i ⟨x,hx⟩,commute_image i σ τ ⟨x,hx⟩,rfl⟩
    · intro x hx
      let i : L →ₐ[F] T := IntermediateField.inclusion le_sup_right
      exact ⟨i ⟨x,hx⟩,commute_image i σ τ ⟨x,hx⟩,rfl⟩
  apply AlgEquiv.ext
  intro x
  obtain ⟨y,hy,he⟩ := (S.mem_map).mp (ht x.property)
  have hyx : y = x := T.val.injective he
  subst y
  exact hy

set_option maxHeartbeats 2000000 in
/-- Realize the given extension and a test extension of the same degree
inside a common finite abelian layer, keeping track of the two inclusions. -/
lemma common_layer [FiniteDimensional F E] [IsAbelianGalois F E]
    [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] :
    ∃ (L U : Type v) (l : Field L) (r : Field U),
      letI := l
      letI := r
      ∃ (a : Algebra F L) (b : Algebra F U) (v : ValuativeRel U) (t : TopologicalSpace U),
        letI := a
        letI := b
        letI := v
        letI := t
        FiniteDimensional F L ∧ IsAbelianGalois F L ∧
        FiniteDimensional F U ∧ IsAbelianGalois F U ∧ IsNonarchimedeanLocalField U ∧
        IsUnramified F U ∧ finrank F U = finrank F E ∧
        Nonempty (E →ₐ[F] L) ∧ Nonempty (U →ₐ[F] L) := by
  let C := AlgebraicClosure E
  letI : Algebra.IsAlgebraic F C := .trans F E C
  let j := IsScalarTower.toAlgHom F E C
  let J := j.fieldRange
  letI : IsAbelianGalois F J := .of_algHom j.equivFieldRange.symm.toAlgHom
  letI : FiniteDimensional F J := Module.Finite.of_surjective j.equivFieldRange.toLinearMap
    j.equivFieldRange.surjective
  obtain ⟨U,d,g,v,t,h,u,e⟩ := test_layer F C (finrank F E) finrank_pos
  let L := J ⊔ U
  let i : J →ₐ[F] L := IntermediateField.inclusion le_sup_left
  exact ⟨L,U,inferInstance,inferInstance,inferInstance,inferInstance,v,t,inferInstance,
    abelian_sup J U,d,g,h,u,e,⟨i.comp j.equivFieldRange.toAlgHom⟩,
    ⟨IntermediateField.inclusion le_sup_right⟩⟩

end LocalField.NFArtin
