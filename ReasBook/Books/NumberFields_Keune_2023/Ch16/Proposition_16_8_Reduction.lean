/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch16.Theorem_16_25_Frobenius
public import Mathlib.FieldTheory.Finite.GaloisField

@[expose] public noncomputable section
universe u v w
open scoped nonZeroDivisors WithZero
open IntermediateField Topology Filter Module IsLocalRing
namespace LocalField.NFArtin
set_option backward.isDefEq.respectTransparency false
local notation "v₀" => ValuativeRel.valuation
variable {F : Type u} {E : Type v} [Field F] [Field E] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [ValuativeRel E] [TopologicalSpace E]
    [IsNonarchimedeanLocalField E] [Algebra F E] [FiniteDimensional F E]
    [(v₀ F).HasExtension (v₀ E)]
open scoped Pointwise
local notation "𝒜" => Valuation.valuationSubring (ValuativeRel.valuation F)
local notation "ℬ" => Valuation.valuationSubring (ValuativeRel.valuation E)
local notation "𝒟" => ValuationSubring.decompositionSubgroup F ℬ
local notation "𝓀₁" => IsLocalRing.ResidueField 𝒜
local notation "𝓀₂" => IsLocalRing.ResidueField ℬ

set_option maxHeartbeats 2000000 in
/-- The residue action, now as automorphisms over the base residue field. -/
def reduceHom : Gal(E/F) →* Gal(𝓀₂/𝓀₁) where
  toFun σ :=
    { MulSemiringAction.toRingAut 𝒟 𝓀₂ ⟨σ,stabilizes σ⟩ with
      commutes' := by
        intro a
        obtain ⟨x,rfl⟩ := residue_surjective a
        change (⟨σ,stabilizes σ⟩ : 𝒟) • residue ℬ (algebraMap 𝒜 ℬ x) =
          residue ℬ (algebraMap 𝒜 ℬ x)
        rw [← ResidueField.residue_smul]
        exact congrArg (residue ℬ) (Subtype.ext (σ.commutes (x : F))) }
  map_one' := by
    apply AlgEquiv.ext
    intro x
    exact one_smul 𝒟 x
  map_mul' := by
    intro σ τ
    apply AlgEquiv.ext
    intro x
    exact mul_smul (⟨σ,stabilizes σ⟩ : 𝒟) (⟨τ,stabilizes τ⟩ : 𝒟) x

lemma reduce_ker : (reduceHom (F := F) (E := E)).ker = inertiaSubgroup F E := by
  ext σ
  constructor
  · intro h
    refine ⟨⟨σ,stabilizes σ⟩,?_,rfl⟩
    apply MonoidHom.mem_ker.mpr
    exact RingEquiv.ext fun x => DFunLike.congr_fun (MonoidHom.mem_ker.mp h) x
  · rintro ⟨τ,hτ,rfl⟩
    apply MonoidHom.mem_ker.mpr
    exact AlgEquiv.ext fun x => DFunLike.congr_fun (MonoidHom.mem_ker.mp hτ) x

set_option maxHeartbeats 2000000 in
lemma reduce_surjective [IsGalois F E] :
    Function.Surjective (reduceHom (F := F) (E := E)) := by
  letI : Finite 𝓀₁ := inferInstanceAs (Finite (ResidueField (v₀ F).integer))
  letI : Fintype 𝓀₁ := Fintype.ofFinite _
  letI : Finite 𝓀₂ := inferInstanceAs (Finite (ResidueField (v₀ E).integer))
  obtain ⟨σ,hσ⟩ := frobenius_lift (F := F) (E := E)
  have he : reduceHom σ.val = FiniteField.frobeniusAlgEquivOfAlgebraic 𝓀₁ 𝓀₂ := by
    apply AlgEquiv.ext
    intro x
    rw [FiniteField.coe_frobeniusAlgEquivOfAlgebraic,← Nat.card_eq_fintype_card]
    exact hσ x
  intro τ
  obtain ⟨n,hn⟩ := (FiniteField.bijective_frobeniusAlgEquivOfAlgebraic_pow 𝓀₁ 𝓀₂).surjective τ
  exact ⟨σ.val ^ (n : ℕ),by rw [map_pow,he]; exact hn⟩

set_option maxHeartbeats 2000000 in
lemma unramified_iff [IsGalois F E] :
    IsUnramified F E ↔ finrank 𝓀₁ 𝓀₂ = finrank F E := by
  let ρ := reduceHom (F := F) (E := E)
  letI : Finite 𝓀₁ := inferInstanceAs (Finite (ResidueField (v₀ F).integer))
  letI : Finite 𝓀₂ := inferInstanceAs (Finite (ResidueField (v₀ E).integer))
  have hs : Function.Surjective ρ := reduce_surjective
  rw [isUnramified_def,← reduce_ker,MonoidHom.ker_eq_bot_iff,← IsGalois.card_aut_eq_finrank,
    ← IsGalois.card_aut_eq_finrank]
  constructor
  · intro hi
    exact Nat.card_congr (Equiv.ofBijective ρ ⟨hi,hs⟩).symm
  · intro hc
    exact (hs.bijective_of_nat_card_le hc.ge).injective

set_option maxHeartbeats 2000000 in
lemma frobenius_order [IsGalois F E] {φ : Gal(E/F)} (hf : IsFrobenius F E φ) :
    orderOf φ = finrank F E := by
  letI : Finite 𝓀₁ := inferInstanceAs (Finite (ResidueField (v₀ F).integer))
  letI : Fintype 𝓀₁ := Fintype.ofFinite _
  letI : Finite 𝓀₂ := inferInstanceAs (Finite (ResidueField (v₀ E).integer))
  let ρ := reduceHom (F := F) (E := E)
  have hi : Function.Injective ρ :=
    (MonoidHom.ker_eq_bot_iff ρ).mp (reduce_ker.trans hf.isUnramified)
  have he : ρ φ = FiniteField.frobeniusAlgEquivOfAlgebraic 𝓀₁ 𝓀₂ := by
    apply AlgEquiv.ext
    intro x
    rw [FiniteField.coe_frobeniusAlgEquivOfAlgebraic,← Nat.card_eq_fintype_card]
    exact hf.residueField_apply x
  rw [← orderOf_injective ρ hi φ,he,FiniteField.orderOf_frobeniusAlgEquivOfAlgebraic]
  exact unramified_iff.mp hf.isUnramified

end LocalField.NFArtin
