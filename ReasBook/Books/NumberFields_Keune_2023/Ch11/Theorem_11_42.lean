/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch11.Theorem_11_42_Field
public import Mathlib.Algebra.Group.Equiv.Basic
public import Mathlib.Algebra.Group.TypeTags.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.Torsion
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.NumberTheory.LocalField.Basic
public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.RingTheory.Valuation.ValuativeRel.Basic

/-! # Theorem 11.27 · Keune, *Number Fields* -/

@[expose] public section

noncomputable section

universe u

open ValuativeRel

namespace IsNonarchimedeanLocalField

open scoped WithZero
open Valued.integer
set_option backward.isDefEq.respectTransparency false in
theorem nfUnitsDecomposition {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {p : ℕ} [Fact p.Prime]
    [CharP (IsLocalRing.ResidueField (valuation F).valuationSubring) p]
    [Algebra ℚ_[p] F] [FiniteDimensional ℚ_[p] F] :
    Finite (CommGroup.torsion Fˣ) ∧ Nonempty (Fˣ ≃* CommGroup.torsion Fˣ ×
      Multiplicative (ℤ × (Fin (Module.finrank ℚ_[p] F) → ℤ_[p]))) := by
  let e := valueGroupWithZeroIsoInt F
  let f : ValueGroupWithZero F →*₀ ℤᵐ⁰ := { e.toMonoidHom with map_zero' := map_zero e }
  let v := Valuation.map f e.strictMono.monotone (valuation F)
  have hv : Function.Surjective v := e.surjective.comp ValuativeRel.valuation_surjective
  have he : v.IsEquiv (valuation F) := fun _ _ => e.strictMono.le_iff_le
  haveI : v.Compatible := ⟨fun x y => ((valuation F).vle_iff_le).trans (he x y).symm⟩
  have hr : v.valuationSubring = (valuation F).valuationSubring := by
    ext x
    change v x ≤ 1 ↔ valuation F x ≤ 1
    simpa using he x 1
  haveI : CharP (IsLocalRing.ResidueField v.valuationSubring) p := by rw [hr]; infer_instance
  haveI : Finite (IsLocalRing.ResidueField v.valuationSubring) := by
    rw [hr]
    exact inferInstanceAs (Finite 𝓀[F])
  exact NFUnits.field (p := p) v hv

theorem nonempty_mulEquiv_units_prod_int_zmod_padicInt
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {p : ℕ} [Fact p.Prime]
    [CharP (IsLocalRing.ResidueField (valuation F).valuationSubring) p]
    [Algebra ℚ_[p] F] [FiniteDimensional ℚ_[p] F] :
    Nonempty (Fˣ ≃* Multiplicative
      (ℤ × ZMod (Nat.card (CommGroup.torsion Fˣ)) ×
        (Fin (Module.finrank ℚ_[p] F) → ℤ_[p]))) := by
  obtain ⟨ht,⟨e⟩⟩ := nfUnitsDecomposition (F := F) (p := p)
  letI := ht
  obtain ⟨ec⟩ := NFUnits.cyclic (F := F)
  exact ⟨e.trans ((MulEquiv.prodCongr ec (MulEquiv.prodMultiplicative _ _)).trans
    (MulEquiv.prodAssoc.symm.trans ((MulEquiv.prodCongr MulEquiv.prodComm (MulEquiv.refl _)).trans
      (MulEquiv.prodAssoc.trans ((MulEquiv.prodCongr (MulEquiv.refl _)
        (MulEquiv.prodMultiplicative _ _).symm).trans (MulEquiv.prodMultiplicative _ _).symm)))))⟩

theorem nonempty_mulEquiv_units_prod_torsion
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {p : ℕ} [Fact p.Prime]
    [CharP (IsLocalRing.ResidueField (valuation F).valuationSubring) p]
    [Algebra ℚ_[p] F] [FiniteDimensional ℚ_[p] F] :
    Nonempty (Fˣ ≃* CommGroup.torsion Fˣ ×
      Multiplicative (ℤ × (Fin (Module.finrank ℚ_[p] F) → ℤ_[p]))) :=
  (nfUnitsDecomposition (F := F) (p := p)).2

end IsNonarchimedeanLocalField
