/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch16.Proposition_16_23_NormFactors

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
variable {L : Type w} [Field L] [ValuativeRel L] [TopologicalSpace L]
    [IsNonarchimedeanLocalField L] [Algebra F L] [FiniteDimensional F L]
    [Algebra E L] [FiniteDimensional E L] [IsScalarTower F E L]
    [(v₀ F).HasExtension (v₀ L)] [(v₀ E).HasExtension (v₀ L)]

set_option maxHeartbeats 2000000 in
/-- Multiplicativity of the residue degrees for compatible local embeddings. -/
lemma residue_mul : finrank κ[F] κ[E] * finrank κ[E] κ[L] = finrank κ[F] κ[L] := by
  letI : Finite κ[F] := inferInstanceAs (Finite (ResidueField (v₀ F).integer))
  letI : Finite κ[E] := inferInstanceAs (Finite (ResidueField (v₀ E).integer))
  letI : Finite κ[L] := inferInstanceAs (Finite (ResidueField (v₀ L).integer))
  letI : IsScalarTower κ[F] κ[E] κ[L] :=
    IsScalarTower.of_algebraMap_eq fun x => by
      obtain ⟨t,rfl⟩ := residue_surjective x
      change residue 𝒪[L] (algebraMap 𝒪[F] 𝒪[L] t) =
        residue 𝒪[L] (algebraMap 𝒪[E] 𝒪[L] (algebraMap 𝒪[F] 𝒪[E] t))
      exact congrArg (residue 𝒪[L]) (Subtype.ext (IsScalarTower.algebraMap_apply F E L (t : F)))
  exact finrank_mul_finrank _ _ _

set_option maxHeartbeats 2000000 in
/-- Compute norms from an intermediate field without assuming that the
intermediate field itself is Galois.  Pass through a finite Galois overfield. -/
lemma norm_via_tower [IsGalois F L] [IsGalois E L] (x : Eˣ) :
    valuation F (𝓝[F,E] x) = (finrank κ[F] κ[E] : ℤ) * valuation E x := by
  let y := Units.map (algebraMap E L).toMonoidHom x
  have hn : 𝓝[E,L] y = x ^ finrank E L := by
    apply Units.ext
    change Algebra.norm E (algebraMap E L (x:E)) = ↑(x ^ finrank E L)
    rw [Algebra.norm_algebraMap,Units.val_pow_eq_pow_val]
  have he : 𝓝[F,L] y = (𝓝[F,E] x) ^ finrank E L := by
    rw [← map_pow,← hn]
    exact Units.ext (Algebra.norm_norm (R := F) (S := E) (a := (y : L))).symm
  have h1 := NFUnitNorm.norm_valuation (F := E) y
  have h2 := NFUnitNorm.norm_valuation (F := F) y
  rw [hn,← zpow_natCast,valuation_zpow] at h1
  rw [he,← zpow_natCast,valuation_zpow,← residue_mul (E := E),Nat.cast_mul,
    mul_assoc,← h1,mul_left_comm] at h2
  exact mul_left_cancel₀ (by exact_mod_cast (finrank_pos (R := E) (M := L)).ne') h2

end LocalField.NFArithmetic
