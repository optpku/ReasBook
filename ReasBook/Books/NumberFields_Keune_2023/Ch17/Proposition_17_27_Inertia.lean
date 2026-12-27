/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch17.Proposition_17_27_Action

@[expose] public noncomputable section
universe u
open scoped BigOperators
open IsLocalRing NumberFieldText.Ch17
namespace NumberField.Ramification.Restriction
set_option backward.isDefEq.respectTransparency false
local notation "v₀" => ValuativeRel.valuation
local notation "O[" K "]" => Valuation.valuationSubring (v₀ K)
local notation "P[" K "]" => maximalIdeal O[K]

variable (F E : Type u) [Field F] [Field E] [Algebra F E]
    [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
    [(v₀ F).HasExtension (v₀ E)]
    [FiniteDimensional F E] [IsGalois F E]

open _root_.LocalField.NFArtin
lemma integral_torsionFree : Module.IsTorsionFree O[F] O[E] := by
  letI := field_dvr F
  apply Module.isTorsionFree_iff_algebraMap_injective.mpr
  intro a b h
  apply Subtype.ext
  apply (algebraMap F E).injective
  exact congrArg (fun x : O[E] => (x:E)) h

set_option maxHeartbeats 1500000 in
/-- The valuation scaling factor is the order of the zeroth lower group. -/
lemma inertia_order : Ideal.ramificationIdx' P[F] P[E] =
    Nat.card (ramificationFiltration F E 0) := by
  let D := O[E].decompositionSubgroup F
  let e : D ≃* Gal(E/F) := MulEquiv.ofBijective D.subtype
    ⟨Subtype.val_injective,fun g => ⟨lift F E g,rfl⟩⟩
  letI : IsGaloisGroup D F E := IsGaloisGroup.of_mulEquiv e (fun _ _ => rfl)
  letI := field_dvr F
  letI := field_dvr E
  letI := integral_torsionFree F E
  letI := NumberField.LocalField.moduleFinite_canonical_integer (F:=F) (E:=E)
  letI : SMulDistribClass D O[E] E :=
    ⟨by intro g x y; exact (g : Gal(E/F)).map_mul (x:E) y⟩
  letI : IsGaloisGroup D O[F] O[E] := IsGaloisGroup.of_isFractionRing D O[F] O[E] F E
  letI : Finite (O[F] ⧸ P[F]) := inferInstanceAs (Finite (ResidueField (v₀ F).integer))
  have h := Ideal.card_inertia_eq_ramificationIdxIn (G:=D) P[F] P[E]
  rw [Ideal.ramificationIdxIn_eq_ramificationIdx P[F] P[E] D] at h
  rw [Ideal.ramificationIdx'_eq_ramificationIdx P[F] P[E] (IsDiscreteValuationRing.not_a_field O[F]),
    ← h,ramificationFiltration]
  change Nat.card (P[E].inertia D) = Nat.card (((P[E]^1).inertia D).map D.subtype)
  rw [pow_one]
  exact (Subgroup.card_subtype _ _).symm

end NumberField.Ramification.Restriction
