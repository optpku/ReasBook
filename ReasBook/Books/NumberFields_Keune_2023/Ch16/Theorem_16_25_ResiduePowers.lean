/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch16.Proposition_16_8_Reduction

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

lemma residue_card : q[E] = q[F] ^ finrank κ[F] κ[E] := by
  letI : Finite κ[F] := inferInstanceAs (Finite (ResidueField (v₀ F).integer))
  letI : Finite κ[E] := inferInstanceAs (Finite (ResidueField (v₀ E).integer))
  letI : Fintype κ[F] := Fintype.ofFinite _
  letI : Fintype κ[E] := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card]
  exact Module.card_eq_pow_finrank

set_option maxHeartbeats 2000000 in
lemma power_on_residue (δ : Gal(E/F)) :
    ∃ k : ℕ, ∀ x : κ[E], reduceHom δ x = x ^ (q[F] ^ k) := by
  letI : Finite κ[F] := inferInstanceAs (Finite (ResidueField (v₀ F).integer))
  letI : Finite κ[E] := inferInstanceAs (Finite (ResidueField (v₀ E).integer))
  letI : Fintype κ[F] := Fintype.ofFinite _
  obtain ⟨k,hk⟩ := (FiniteField.bijective_frobeniusAlgEquivOfAlgebraic_pow κ[F] κ[E]).surjective
    (reduceHom δ)
  refine ⟨k.val,fun x => ?_⟩
  rw [← hk,AlgEquiv.coe_pow,FiniteField.coe_frobeniusAlgEquivOfAlgebraic_iterate,
    Nat.card_eq_fintype_card]

set_option maxHeartbeats 2000000 in
lemma frobenius_power {φ σ : Gal(E/F)} (hφ : IsFrobenius F E φ)
    (k : ℕ) (h : ∀ x : κ[E], reduceHom σ x = x ^ (q[F] ^ k)) :
    σ = φ ^ k := by
  let ρ := reduceHom (F := F) (E := E)
  have hi : Function.Injective ρ := (MonoidHom.ker_eq_bot_iff ρ).mp
    (reduce_ker.trans hφ.isUnramified)
  apply hi
  rw [map_pow]
  apply AlgEquiv.ext
  intro x
  have hr : ⇑(ρ φ) = (· ^ q[F]) := funext hφ.residueField_apply
  rw [AlgEquiv.coe_pow,hr,pow_iterate]
  exact h x

end LocalField.NFArithmetic
