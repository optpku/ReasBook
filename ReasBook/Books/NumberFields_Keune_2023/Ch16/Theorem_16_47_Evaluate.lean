/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch16.Theorem_16_47_Symbol
public import NumberFields_Keune_2023.Ch16.Theorem_16_47_Frobenius

@[expose] public noncomputable section
universe u
open scoped WithZero
namespace LocalField.NFTame
set_option backward.isDefEq.respectTransparency false
variable {F E : Type u} [Field F] [Field E] [Algebra F E] {n : ℕ}
variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

local notation "v₀" => ValuativeRel.valuation
local notation "κ[" K "]" => IsLocalRing.ResidueField (Valuation.valuationSubring (v₀ K))
local notation "𝒪[" K "]" => Valuation.valuationSubring (v₀ K)
local notation "q[" K "]" => Nat.card κ[K]
variable {ψ : (T : Type u) → [Field T] → [Algebra F T] → [FiniteDimensional F T] →
    [IsAbelianGalois F T] → Fˣ →* Gal(T/F)}

open NFArtin
set_option maxHeartbeats 1600000 in
/-- Evaluate the pairing on the two sets of generators. We use the
actual valuation subring; the equation hA transports only the presentation
of a compatible valuation, not a new choice of residue map. -/
lemma evaluate_units (hψ : IsArtinFamily F ψ) (hn : 0 < n)
    (hζ : (primitiveRoots n F).Nonempty)
    (A : ValuationSubring F) (hA : A = 𝒪[F]) (hq : n + 1 = Nat.card (IsLocalRing.ResidueField A))
    (ρ : rootsOfUnity n F ≃* (IsLocalRing.ResidueField A)ˣ)
    (hρ : ∀ ξ : rootsOfUnity n F, ∃ u : A.unitGroup,
      (u : Fˣ) = (ξ : Fˣ) ∧ ρ ξ = A.unitGroupToResidueFieldUnits u)
    (T : SteinbergSymbol F (rootsOfUnity n F))
    (hT : ∀ (K : Type u) [Field K] [Algebra F K] [FiniteDimensional F K] [IsAbelianGalois F K]
        (a b : Fˣ) (r : K), r ^ n = algebraMap F K (b : F) →
        IntermediateField.adjoin F ({r} : Set K) = ⊤ →
        algebraMap F K ((T.toFun a b : Fˣ) : F) = ψ K a r / r)
    (π : Fˣ) (hπ : valuation F π = 1) :
    (∀ u w : A.unitGroup, ρ (T.toFun u w) = 1) ∧
      ∀ w : A.unitGroup, ρ (T.toFun π w) = A.unitGroupToResidueFieldUnits w := by
  subst A
  obtain ⟨L,hfd,hgal,hL⟩ := radical_field F hn hζ
  letI := hfd
  letI := hgal
  have aux (w : 𝒪[F].unitGroup) :
      (∀ u : 𝒪[F].unitGroup, ρ (T.toFun u w) = 1) ∧
      ρ (T.toFun π w) = 𝒪[F].unitGroupToResidueFieldUnits w := by
    obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq
      (algebraMap F (AlgebraicClosure F) ((w:Fˣ):F)) hn
    let y : L := ⟨z,hL w z hz⟩
    let K := IntermediateField.adjoin F ({y} : Set L)
    let r : K := ⟨y, IntermediateField.mem_adjoin_simple_self _ _⟩
    have hr : r^n = algebraMap F K ((w:Fˣ):F) := Subtype.ext (Subtype.ext hz)
    have hg : IntermediateField.adjoin F ({r} : Set K) = ⊤ := by
      apply IntermediateField.map_injective K.val
      rw [IntermediateField.adjoin_map,Set.image_singleton]
      exact (IntermediateField.lift_top F K).symm
    obtain ⟨v,t,hl,he⟩ := extend F K
    letI := v
    letI := t
    letI := hl
    letI := he
    obtain ⟨hu,hp⟩ := unit_layer hψ hn hq ρ hρ w r hr hg
      (fun a => T.toFun a w) (fun a => hT K a w r hr hg)
    exact ⟨fun u => hu u ((valuation_eq_zero_iff F _).mpr u.property),hp π hπ⟩
  exact ⟨fun u w => (aux w).1 u,fun w => (aux w).2⟩

end LocalField.NFTame
