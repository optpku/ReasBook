/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch16.Theorem_16_25_TestInertia
public import NumberFields_Keune_2023.Ch16.Theorem_16_25_LiftRestriction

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
variable (L : IntermediateField F (AlgebraicClosure F))
    [FiniteDimensional F L] [IsAbelianGalois F L] [ValuativeRel L]
    [TopologicalSpace L] [IsNonarchimedeanLocalField L]

set_option maxHeartbeats 2000000 in
/-- Realize the fixed field in the chosen algebraic closure.  The
restriction to U detects inertia over this fixed field. -/
lemma cyclic_field (U : 𝓘) [FiniteDimensional F U] [IsAbelianGalois F U]
    [ValuativeRel U] [TopologicalSpace U] [IsNonarchimedeanLocalField U]
    (hU : IsUnramified F U) (j : U →ₐ[F] L)
    {ρ : Fˣ →* Gal(L/F)} (hr : HasKernels ρ) (H : Subgroup Gal(L/F))
    (hsep : ∀ τ ∈ H, restrictAlong j τ = 1 → τ = 1) :
    ∃ (M : 𝓘) (hm : M ≤ L) (_ : FiniteDimensional F M),
      (∀ x, x ∈ Algebra.normGroup F M ↔ ρ x ∈ H) ∧
      ∀ (v : ValuativeRel M) (t : TopologicalSpace M),
        letI := v
        letI := t
        letI : Algebra M L := (IntermediateField.inclusion hm).toRingHom.toAlgebra
        IsNonarchimedeanLocalField M → IsUnramified M L := by
  let S := fixedField H
  let jS := L.val.comp S.val
  let M := jS.fieldRange
  have hm : M ≤ L := by
    rintro _ ⟨x,rfl⟩
    exact x.val.property
  letI : FiniteDimensional F M := Module.Finite.of_surjective
    jS.equivFieldRange.toLinearMap jS.equivFieldRange.surjective
  refine ⟨M,hm,inferInstance,?_,?_⟩
  · intro x
    rw [show Algebra.normGroup F M = Algebra.normGroup F S from NFNormOrder.norm_image jS,
      ← hr,fixingSubgroup_fixedField]
  · intro v t loc
    let iM : M →ₐ[F] L := IntermediateField.inclusion hm
    letI : Algebra M L := iM.toRingHom.toAlgebra
    letI : IsScalarTower F M L := .of_algebraMap_eq' iM.comp_algebraMap.symm
    letI : FiniteDimensional M L := .right F M L
    apply test_inertia j hU
    intro δ hd
    have ht : δ.restrictScalars F ∈ H := by
      rw [← fixingSubgroup_fixedField H,IntermediateField.mem_fixingSubgroup_iff]
      intro x hx
      exact δ.commutes (jS.equivFieldRange ⟨x,hx⟩)
    have he := hsep _ ht hd
    exact AlgEquiv.ext fun x => DFunLike.congr_fun he x

end LocalField.NFArithmetic
