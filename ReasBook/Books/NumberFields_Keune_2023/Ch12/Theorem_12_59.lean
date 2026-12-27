/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch12.Theorem_12_59_Main
public import NumberFields_Keune_2023.Ch12.Proposition_12_32_Herbrand
public import NumberFields_Keune_2023.Ch12.Proposition_12_56_GaloisUnits
public import NumberFields_Keune_2023.Ch12.Theorem_12_59_Units
public import Mathlib.FieldTheory.Galois.IsGaloisGroup
public import Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification
public import Mathlib.RepresentationTheory.Rep.Basic

/-! # Theorem 12.24 · Keune, *Number Fields* -/

@[expose] public section

noncomputable section

open scoped NumberField

universe u v

section

namespace NumberField.GaloisUnits

variable (K : Type) (L : Type v) [Field K] [Field L] [Algebra K L] [NumberField K]
  [NumberField L] [IsGalois K L] [FiniteDimensional K L] [Fintype (Gal(L/K))]
  [IsCyclic (Gal(L/K))]

theorem herbrandQuotient_galoisUnits (σ : Gal(L/K))
    (hσ : ∀ x : Gal(L/K), x ∈ Subgroup.zpowers σ)
    [DecidablePred (fun v : InfinitePlace K ↦ ¬ v.IsUnramifiedIn L)] :
    letI : CommGroup Gal(L/K) := IsCyclic.commGroup
    (Rep.FiniteCyclicGroup.herbrandQuotient (G := Gal(L/K)) (R := ℤ)
        (Rep.ofMulDistribMulAction Gal(L/K) (𝓞 L)ˣ) σ : ℚ) =
      (Module.finrank K L : ℚ) /
        (2 : ℚ) ^ Nat.card {v : InfinitePlace K // ¬ v.IsUnramifiedIn L} := by
  letI : CommGroup Gal(L/K) := IsCyclic.commGroup
  exact NFGlobal.global_units K L (MulEquiv.refl Gal(L/K)) (fun _ _ => rfl) σ hσ

theorem herbrandQuotient_units_eq_finrank_div_two_pow (G : Type v) [CommGroup G]
    [Fintype G] [MulSemiringAction G L] [IsGaloisGroup G K L]
    (σ : G) (hσ : ∀ x : G, x ∈ Subgroup.zpowers σ)
    [DecidablePred (fun v : InfinitePlace K ↦ ¬ v.IsUnramifiedIn L)] :
    letI : MulDistribMulAction G (𝓞 L)ˣ :=
      NumberField.Units.ringOfIntegersUnitsMulDistribMulAction L G
    (Rep.FiniteCyclicGroup.herbrandQuotient (G := G) (R := ℤ)
        (Rep.ofMulDistribMulAction G (𝓞 L)ˣ) σ : ℚ) =
      (Module.finrank K L : ℚ) /
        (2 : ℚ) ^ Nat.card {v : InfinitePlace K // ¬ v.IsUnramifiedIn L} := by
  letI := NumberField.Units.ringOfIntegersUnitsMulDistribMulAction L G
  exact NFGlobal.global_units K L (IsGaloisGroup.mulEquivAlgEquiv G K L)
    (fun _ _ => rfl) σ hσ

end NumberField.GaloisUnits

end
