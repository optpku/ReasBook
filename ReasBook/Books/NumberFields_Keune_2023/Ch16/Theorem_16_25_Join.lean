/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch16.Proposition_16_8_Uniformizers

@[expose] public noncomputable section
universe u v w
open scoped nonZeroDivisors WithZero
open IntermediateField Topology Filter Module IsLocalRing
namespace LocalField.NFArithmetic
set_option backward.isDefEq.respectTransparency false
local notation "v₀" => ValuativeRel.valuation
open NFArtin
local notation "κ[" K "]" => IsLocalRing.ResidueField (Valuation.valuationSubring (ValuativeRel.valuation K))
local notation "𝒪[" K "]" => Valuation.valuationSubring (ValuativeRel.valuation K)
local notation "q[" K "]" => Nat.card κ[K]
local notation "𝓝[" K "," L "]" => Units.map (Algebra.norm K : L →* K)
variable {F : Type u} {Ω : Type v} [Field F] [Field Ω] [Algebra F Ω]
    (A B : IntermediateField F Ω)
local notation "J" => (A ⊔ B : IntermediateField F Ω)
local notation "iA" => (IntermediateField.inclusion (le_sup_left : A ≤ A ⊔ B))
local notation "iB" => (IntermediateField.inclusion (le_sup_right : B ≤ A ⊔ B))

set_option maxHeartbeats 2000000 in
lemma generated (S : IntermediateField F J) (ha : ∀ a : A, iA a ∈ S)
    (hb : ∀ b : B, iB b ∈ S) : S = ⊤ := by
  let T := A ⊔ B
  have ht : T ≤ S.map T.val := by
    refine sup_le ?_ ?_
    · intro x hx
      exact ⟨iA ⟨x,hx⟩,ha _,rfl⟩
    · intro x hx
      exact ⟨iB ⟨x,hx⟩,hb _,rfl⟩
  apply top_unique
  intro x _
  obtain ⟨y,hy,he⟩ := (S.mem_map).mp (ht x.property)
  exact (show y = x from T.val.injective he) ▸ hy

set_option maxHeartbeats 2000000 in
lemma join_ext (σ τ : Gal(J/F))
    (ha : ∀ a : A, σ (iA a) = τ (iA a)) (hb : ∀ b : B, σ (iB b) = τ (iB b)) : σ = τ := by
  let S : IntermediateField F J :=
    { AlgHom.equalizer σ.toAlgHom τ.toAlgHom with
      inv_mem' := by
        intro x hx
        change σ x = τ x at hx
        change σ x⁻¹ = τ x⁻¹
        rw [map_inv₀,map_inv₀,hx] }
  apply AlgEquiv.ext
  intro x
  change x ∈ S
  rw [generated A B S ha hb]
  exact mem_top

set_option maxHeartbeats 2000000 in
lemma galois_join [FiniteDimensional F A] [IsGalois F A] :
    letI : Algebra B J := (iB).toRingHom.toAlgebra
    IsGalois B J := by
  letI : Algebra B J := (iB).toRingHom.toAlgebra
  letI : IsGalois F (iA).fieldRange := IsGalois.of_algEquiv (iA).equivFieldRange
  letI : FiniteDimensional F (iA).fieldRange :=
    Module.Finite.of_surjective (iA).equivFieldRange.toLinearMap (iA).equivFieldRange.surjective
  letI : IsGalois (iB).fieldRange J := IsGalois.sup_right (iA).fieldRange (iB).fieldRange
    (generated A B _ (fun x => (le_sup_left : (iA).fieldRange ≤ (iA).fieldRange ⊔ (iB).fieldRange) (show iA x ∈ (iA).fieldRange from ⟨_,rfl⟩))
      (fun x => (le_sup_right : (iB).fieldRange ≤ (iA).fieldRange ⊔ (iB).fieldRange) (show iB x ∈ (iB).fieldRange from ⟨_,rfl⟩)))
  refine IsGalois.of_equiv_equiv (f := (iB).equivFieldRange.symm.toRingEquiv)
    (g := RingEquiv.refl J) ?_
  apply RingHom.ext
  intro x
  exact congrArg Subtype.val ((iB).equivFieldRange.apply_symm_apply x)

end LocalField.NFArithmetic
