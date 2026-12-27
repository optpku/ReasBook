/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch16.Theorem_16_25_Join
public import NumberFields_Keune_2023.Ch16.Proposition_16_14_Reverse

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

open NFNormOrder

/-- A single finite layer with the norm kernels on all of its subfields.
The normalization on unramified quotients is not yet prescribed. -/
def HasKernels {F : Type u} {L : Type v} [Field F] [Field L] [Algebra F L]
    (ρ : Fˣ →* Gal(L/F)) : Prop :=
  ∀ (S : IntermediateField F L) (x : Fˣ), ρ x ∈ S.fixingSubgroup ↔ x ∈ Algebra.normGroup F S

set_option maxHeartbeats 2000000 in
lemma fixes_iff {F : Type u} {L K : Type v} [Field F] [Field L] [Field K]
    [Algebra F L] [Algebra F K] [Normal F K]
    [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] {ρ : Fˣ →* Gal(L/F)}
    (hr : HasKernels ρ) (i : K →ₐ[F] L) (x : Fˣ) :
    restrictAlong i (ρ x) = 1 ↔ x ∈ Algebra.normGroup F K := by
  rw [← norm_image i,← hr,IntermediateField.mem_fixingSubgroup_iff]
  constructor
  · intro h
    rintro _ ⟨z,rfl⟩
    exact (restrictAlong_commutes i (ρ x) z).symm.trans
      (congrArg (fun σ : Gal(K/F) => i (σ z)) h)
  · intro h
    apply AlgEquiv.ext
    intro z
    apply i.injective
    exact (restrictAlong_commutes i (ρ x) z).trans (h _ ⟨z,rfl⟩)

variable {F : Type u} {Ω : Type v} [Field F] [Field Ω] [Algebra F Ω]
    (A B : IntermediateField F Ω)
local notation "J" => (A ⊔ B : IntermediateField F Ω)
local notation "iA" => (IntermediateField.inclusion (le_sup_left : A ≤ A ⊔ B))
local notation "iB" => (IntermediateField.inclusion (le_sup_right : B ≤ A ⊔ B))

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

set_option maxHeartbeats 2000000 in
lemma lift_norm_action [IsGalois F A] [FiniteDimensional F A] [FiniteDimensional F B]
    {ρ : Fˣ →* Gal(A/F)} (hr : HasKernels ρ) (x : Fˣ) (hx : x ∈ Algebra.normGroup F B) :
    letI : Algebra B J := (iB).toRingHom.toAlgebra
    ∃ δ : Gal(J/B), ∀ a : A, iA (ρ x a) = δ (iA a) := by
  letI : Algebra B J := (iB).toRingHom.toAlgebra
  letI : IsScalarTower F B J := .of_algebraMap_eq' (iB).comp_algebraMap.symm
  letI : FiniteDimensional B J := .right F B J
  letI : IsGalois B J := galois_join A B
  let r : Gal(J/B) →* Gal(A/F) := (restrictAlong iA).comp (AlgEquiv.restrictScalarsHom F)
  let S := fixedField r.range
  have hrange : (A.val.comp S.val).fieldRange ≤ B := by
    rintro _ ⟨a,rfl⟩
    have h : iA a ∈ Set.range (algebraMap B J) := by
      apply (IsGalois.mem_range_algebraMap_iff_fixed (F := B) (iA a)).mpr
      intro δ
      have hh : r δ a = a := (mem_fixedField_iff r.range _).mp a.property _ ⟨δ,rfl⟩
      exact (restrictAlong_commutes iA (δ.restrictScalars F) a).symm.trans (congrArg iA hh)
    obtain ⟨b,hb⟩ := h
    change (a.val : Ω) ∈ B
    exact (show (b : Ω) = (a.val : Ω) from congrArg Subtype.val hb) ▸ b.property
  let e := (A.val.comp S.val).equivFieldRange
  letI : FiniteDimensional F (A.val.comp S.val).fieldRange :=
    Module.Finite.of_surjective e.toLinearMap e.surjective
  have hmem : ρ x ∈ r.range := by
    rw [← fixingSubgroup_fixedField r.range,hr,← norm_image (A.val.comp S.val)]
    exact norm_antitone _ _ hrange hx
  obtain ⟨δ,hδ⟩ := hmem
  refine ⟨δ,fun a => ?_⟩
  rw [← hδ]
  exact restrictAlong_commutes iA (δ.restrictScalars F) a

end LocalField.NFArithmetic
