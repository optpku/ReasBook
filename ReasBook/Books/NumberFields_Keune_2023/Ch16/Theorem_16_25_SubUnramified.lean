/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch16.Theorem_16_25_NormDegree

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
variable {F : Type u} {E : Type v} [Field F] [Field E] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [ValuativeRel E] [TopologicalSpace E]
    [IsNonarchimedeanLocalField E] [Algebra F E] [FiniteDimensional F E]
    [(v₀ F).HasExtension (v₀ E)]

set_option maxHeartbeats 2000000 in
lemma residue_le [IsGalois F E] : finrank κ[F] κ[E] ≤ finrank F E := by
  letI : Finite κ[F] := inferInstanceAs (Finite (ResidueField (v₀ F).integer))
  letI : Finite κ[E] := inferInstanceAs (Finite (ResidueField (v₀ E).integer))
  rw [← IsGalois.card_aut_eq_finrank,← IsGalois.card_aut_eq_finrank]
  exact Nat.card_le_card_of_surjective _ reduce_surjective

variable {L : Type w} [Field L] [ValuativeRel L] [TopologicalSpace L]
    [IsNonarchimedeanLocalField L] [Algebra F L] [FiniteDimensional F L]
    [Algebra E L] [FiniteDimensional E L] [IsScalarTower F E L]
    [(v₀ F).HasExtension (v₀ L)] [(v₀ E).HasExtension (v₀ L)]

/-- An intermediate Galois extension of an unramified extension is unramified. -/
lemma unramified_sub [IsGalois F L] [IsGalois F E] (h : IsUnramified F L) :
    IsUnramified F E := by
  letI : IsGalois E L := .tower_top_of_isGalois F E L
  apply unramified_iff.mpr
  apply le_antisymm residue_le
  apply Nat.le_of_mul_le_mul_right _ (finrank_pos (R := E) (M := L))
  rw [finrank_mul_finrank,← unramified_iff.mp h,← residue_mul (E := E)]
  exact Nat.mul_le_mul_left _ residue_le

lemma frob_exists [IsGalois F E] (h : IsUnramified F E) : ∃ φ : Gal(E/F), IsFrobenius F E φ := by
  obtain ⟨φ,hφ⟩ := frobenius_lift (F := F) (E := E)
  exact ⟨φ.val,h,φ.property,hφ⟩

end LocalField.NFArithmetic
