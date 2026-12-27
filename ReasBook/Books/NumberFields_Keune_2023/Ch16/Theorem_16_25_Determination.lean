/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch16.Theorem_16_25_Paired
public import NumberFields_Keune_2023.Ch16.Theorem_16_25_Normalize
public import NumberFields_Keune_2023.Ch16.Theorem_16_25_LiftRestriction
public import NumberFields_Keune_2023.Ch16.Theorem_16_25_Prescription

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
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
local notation "Ω" => AlgebraicClosure F
local notation "𝓘" => IntermediateField F (AlgebraicClosure F)

set_option maxHeartbeats 2000000 in
/-- Restricting a common norm action after normalizing it on an unramified
test layer computes the indicated value whenever the test degree is a
multiple of d.  We allow arbitrary larger abelian composita. -/
def DeterminedAt (E : 𝓘) [FiniteDimensional F E] [IsAbelianGalois F E]
    (a : Fˣ) (σ : Gal(E/F)) (d : ℕ) : Prop :=
  ∀ (U L : 𝓘) [FiniteDimensional F U] [IsAbelianGalois F U] [ValuativeRel U]
    [TopologicalSpace U] [IsNonarchimedeanLocalField U] [FiniteDimensional F L]
    [IsAbelianGalois F L] (he : E ≤ L) (hu : U ≤ L),
    d ∣ finrank F U → ∀ (ρ : Fˣ →* Gal(L/F)), HasKernels ρ →
    ∀ (φ : Gal(U/F)), IsFrobenius F U φ →
    ∀ r : ℤ, (∀ x, (restrictAlong (IntermediateField.inclusion hu) (ρ x)) ^ r =
      φ ^ valuation F x) →
    (restrictAlong (IntermediateField.inclusion he) (ρ a)) ^ r = σ

set_option maxHeartbeats 2000000 in
lemma determined [CharZero F] (E : 𝓘) [FiniteDimensional F E] [IsAbelianGalois F E]
    {a : Fˣ} {σ : Gal(E/F)} (hσ : IsFiniteArithmeticReciprocity E a σ) :
    ∃ d : ℕ, 0 < d ∧ DeterminedAt E a σ d := by
  obtain ⟨M,hM,vM,tM,locM,vT,tT,locT,π,ψ,_,_,_,_,hπ,hψ,hn,hc⟩ := hσ
  letI : (v₀ F).HasExtension (v₀ M) := automatic
  letI : Finite κ[F] := inferInstanceAs (Finite (ResidueField (v₀ F).integer))
  letI : Finite κ[M] := inferInstanceAs (Finite (ResidueField (v₀ M).integer))
  let f := finrank κ[F] κ[M]
  have hf : 0 < f := finrank_pos
  refine ⟨finrank F E * f,Nat.mul_pos finrank_pos hf,?_⟩
  intro U L dU gU vU tU locU dL gL he hu hd ρ hr φ hφ r hnorm
  letI : (v₀ F).HasExtension (v₀ U) := automatic
  let i : E →ₐ[F] L := IntermediateField.inclusion he
  let j : U →ₐ[F] L := IntermediateField.inclusion hu
  let b := 𝓝[F,M] π
  have hb : valuation F b = (f : ℤ) := by
    dsimp [b,f]
    rw [norm_separable,hπ,mul_one]
  have ha : restrictAlong i (ρ a) = restrictAlong i (ρ b) := by
    rw [← div_eq_one, ← map_div, ← map_div, fixes_iff hr]
    exact hn
  let T := E ⊔ M
  let D := L ⊔ M
  let iM : M →ₐ[F] T := IntermediateField.inclusion le_sup_right
  let jM : M →ₐ[F] D := IntermediateField.inclusion le_sup_right
  letI : Algebra M T := iM.toRingHom.toAlgebra
  letI : Algebra M D := jM.toRingHom.toAlgebra
  obtain ⟨δ,hδ⟩ := lift_norm_action L M hr b ⟨π,rfl⟩
  obtain ⟨k,hk,hk'⟩ := paired E U L M he hu σ (ρ b) φ hφ ψ δ hψ hc hδ
  have hord : Nat.card Gal(E/F) * f ∣ orderOf φ := by
    rw [IsGalois.card_aut_eq_finrank, frobenius_order hφ]
    exact hd
  have hq := hnorm b
  rw [hk',hb] at hq
  rw [ha,hk]
  exact detect σ φ hf hord hq

end LocalField.NFArithmetic
