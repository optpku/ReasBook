/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch11.Theorem_11_42_Canonical
public import NumberFields_Keune_2023.Ch11.Lemma_11_41
public import NumberFields_Keune_2023.Ch11.Theorem_11_19_Containment
public import Mathlib.Algebra.Module.TransferInstance
public import Mathlib.RingTheory.Algebraic.Integral

@[expose] public noncomputable section
namespace NFUnits
open IsLocalRing Module Multiplicative
open scoped Pointwise WithZero
set_option backward.isDefEq.respectTransparency false
variable {p : ℕ} [hp : Fact p.Prime] {A : Type*} [CommRing A] [IsDomain A] [CharZero A]
  [IsDiscreteValuationRing A] [CharP (ResidueField A) p]
  {M : Type*} [AddCommGroup M] [Module ℤ_[p] M] (u : Multiplicative M →* A)

set_option maxHeartbeats 1500000 in
lemma field {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] [Algebra ℚ_[p] F] [FiniteDimensional ℚ_[p] F]
    (v : Valuation F ℤᵐ⁰) [v.Compatible] [CharP (ResidueField v.valuationSubring) p]
    [Finite (ResidueField v.valuationSubring)] (hv : Function.Surjective v) :
    Finite (CommGroup.torsion Fˣ) ∧ Nonempty (Fˣ ≃* CommGroup.torsion Fˣ ×
      Multiplicative (ℤ × (Fin (finrank ℚ_[p] F) → ℤ_[p]))) := by
  letI := IsTopologicalAddGroup.rightUniformSpace F
  haveI := isUniformAddGroup_of_addCommGroup (G := F)
  let R := v.valuationSubring
  haveI : v.HasExtension v := ⟨fun _ _ => Iff.rfl⟩
  haveI := NFLift.dvr v v hv
  haveI := NFLift.complete v
  let f := (algebraMap ℚ_[p] F).comp (algebraMap ℤ_[p] ℚ_[p])
  have hf : Function.Injective f := (algebraMap ℚ_[p] F).injective.comp
    (IsFractionRing.injective ℤ_[p] ℚ_[p])
  letI : Algebra ℤ_[p] F := f.toAlgebra
  letI : Algebra ℤ_[p] R := (f.codRestrict R (bounded v f hf)).toAlgebra
  haveI : IsScalarTower ℤ_[p] ℚ_[p] F := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : IsScalarTower ℤ_[p] R F := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : IsTorsionFree ℤ_[p] R := Module.isTorsionFree_iff_algebraMap_injective.mpr
    (fun _ _ h => hf (congrArg (fun z : R => z.val) h))
  haveI := finite_ring (p := p) R
  have hd : finrank ℚ_[p] F = finrank ℤ_[p] R :=
    Algebra.IsAlgebraic.finrank_of_isFractionRing ℤ_[p] ℚ_[p] R F
  have hm : Nonempty (Module ℤ_[p] (Additive R.principalUnitGroup)) := by
    rw [← R.higherPrincipalUnitGroup_one]
    exact ⟨ValuationSubring.higherPrincipalUnitGroupModule (p := p) v 1 one_ne_zero⟩
  letI := hm.some
  letI := R.principalUnitGroupEquiv.symm.toAdditive.module ℤ_[p]
  obtain ⟨H,hH,⟨e⟩⟩ := units (p := p) (A := R)
  letI := hH
  obtain ⟨ev⟩ := split_val v hv
  rw [hd]
  let E : Fˣ ≃* H × Multiplicative (ℤ × (Fin (finrank ℤ_[p] R) → ℤ_[p])) :=
    ev.trans ((MulEquiv.prodCongr e (MulEquiv.refl _)).trans
      (MulEquiv.prodAssoc.trans (MulEquiv.prodCongr (MulEquiv.refl _)
        (MulEquiv.prodComm.trans (MulEquiv.prodMultiplicative _ _).symm))))
  obtain ⟨et⟩ := canonical E
  exact ⟨Finite.of_injective _ et.injective,⟨E.trans (MulEquiv.prodCongr et.symm (MulEquiv.refl _))⟩⟩

end NFUnits
