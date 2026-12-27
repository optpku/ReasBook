/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch16.Lemma_16_61
public import Mathlib.NumberTheory.NumberField.Ideal.Basic
public import Mathlib.RingTheory.RootsOfUnity.Basic
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import Mathlib.LinearAlgebra.FreeModule.Finite.Quotient
public import Mathlib.LinearAlgebra.FreeModule.IdealQuotient
public import Mathlib.RingTheory.Ideal.Norm.AbsNorm
public import Mathlib.Algebra.Group.Subgroup.Finite

@[expose] public section

noncomputable section

universe u

namespace NumberField

def residuePowerResidue {F : Type u} [Field F] [Fintype F] (n : ℕ) [NeZero n]
    (q : ℕ) (hq : Fintype.card F = q) (hn : n ∣ q - 1) (x : Fˣ) : rootsOfUnity n F :=
  rootsOfUnity.mkOfPowEq ((x : F) ^ ((q - 1) / n)) (by
    have hqn : q - 1 = n * ((q - 1) / n) := (Nat.mul_div_cancel' hn).symm
    rw [← pow_mul, mul_comm ((q - 1) / n) n, ← hqn, ← hq]
    have h := pow_card_eq_one' (G := Fˣ) (x := x)
    rw [Nat.card_units, Nat.card_eq_fintype_card] at h
    exact congrArg Units.val h)

@[simp]
theorem residuePowerResidue_coe {F : Type u} [Field F] [Fintype F] (n : ℕ) [NeZero n]
    (q : ℕ) (hq : Fintype.card F = q) (hn : n ∣ q - 1) (x : Fˣ) :
    ((residuePowerResidue n q hq hn x : Fˣ) : F) = (x : F) ^ ((q - 1) / n) :=
  rfl

def residuePowerResidueQuot {K : Type u} [Field K] [CharZero K] [NumberField K] {n : ℕ}
    [NeZero n] (𝔭 : Ideal (𝓞 K)) (h𝔭 : 𝔭.IsMaximal)
    (_h𝔭n : ¬ Ideal.span {(n : 𝓞 K)} ≤ 𝔭)
    (hn : n ∣ Nat.card (𝓞 K ⧸ 𝔭) - 1) (α : (𝓞 K)ˣ) :
    rootsOfUnity n (𝓞 K ⧸ 𝔭) :=
  letI : Field (𝓞 K ⧸ 𝔭) := Ideal.Quotient.field 𝔭
  letI : Fintype (𝓞 K ⧸ 𝔭) := Fintype.ofFinite (𝓞 K ⧸ 𝔭)
  residuePowerResidue n (Nat.card (𝓞 K ⧸ 𝔭)) (Nat.card_eq_fintype_card.symm) hn
    (Units.map (Ideal.Quotient.mk 𝔭).toMonoidHom α)

theorem residuePowerResidueQuot_coe {K : Type u} [Field K] [CharZero K] [NumberField K]
    {n : ℕ} [NeZero n] (𝔭 : Ideal (𝓞 K)) (h𝔭 : 𝔭.IsMaximal)
    (h𝔭n : ¬ Ideal.span {(n : 𝓞 K)} ≤ 𝔭) (hn : n ∣ Nat.card (𝓞 K ⧸ 𝔭) - 1)
    (α : (𝓞 K)ˣ) :
    ((residuePowerResidueQuot 𝔭 h𝔭 h𝔭n hn α : (𝓞 K ⧸ 𝔭)ˣ) : 𝓞 K ⧸ 𝔭) =
      ((Ideal.Quotient.mk 𝔭 (α : 𝓞 K)) ^ ((Nat.card (𝓞 K ⧸ 𝔭) - 1) / n)) := rfl

def reduceRootsOfUnity {K : Type u} [Field K] [NumberField K] (𝔭 : Ideal (𝓞 K))
    (n : ℕ) : rootsOfUnity n (𝓞 K) →* rootsOfUnity n (𝓞 K ⧸ 𝔭) :=
  (Ideal.rootsOfUnityMapQuot 𝔭 n).codRestrict _ fun x ↦
    (mem_rootsOfUnity _ _).mpr (by
      rw [← map_pow]
      have hx : x ^ n = 1 :=
        Subtype.ext ((mem_rootsOfUnity _ _).mp x.property)
      rw [hx, map_one])

theorem natCard_rootsOfUnity_quot {K : Type u} [Field K] [CharZero K] [NumberField K]
    {n : ℕ} [NeZero n] {ζ : K} (hζ : IsPrimitiveRoot ζ n)
    (𝔭 : Ideal (𝓞 K)) (h𝔭 : 𝔭.IsMaximal)
    (h𝔭n : ¬ Ideal.span {(n : 𝓞 K)} ≤ 𝔭) : Nat.card (rootsOfUnity n (𝓞 K ⧸ 𝔭)) = n := by
  letI : Field (𝓞 K ⧸ 𝔭) := Ideal.Quotient.field 𝔭
  have hinj : Function.Injective (reduceRootsOfUnity 𝔭 n) := fun _ _ h ↦
    rootsOfUnityMapQuot_injective hζ h𝔭 h𝔭n (congrArg Subtype.val h)
  apply le_antisymm (card_rootsOfUnity (𝓞 K ⧸ 𝔭) n)
  calc
    n = Nat.card (rootsOfUnity n (𝓞 K)) := hζ.toInteger_isPrimitiveRoot.card_rootsOfUnity.symm
    _ ≤ Nat.card (rootsOfUnity n (𝓞 K ⧸ 𝔭)) := Nat.card_le_card_of_injective _ hinj

theorem natCard_rootsOfUnity_eq {K : Type u} [Field K] [CharZero K] [NumberField K] {n : ℕ}
    [NeZero n] {ζ : K} (hζ : IsPrimitiveRoot ζ n) (𝔭 : Ideal (𝓞 K)) (h𝔭 : 𝔭.IsMaximal)
    (h𝔭n : ¬ Ideal.span {(n : 𝓞 K)} ≤ 𝔭) :
    Nat.card (rootsOfUnity n (𝓞 K)) = Nat.card (rootsOfUnity n (𝓞 K ⧸ 𝔭)) :=
  hζ.toInteger_isPrimitiveRoot.card_rootsOfUnity.trans
    (natCard_rootsOfUnity_quot hζ 𝔭 h𝔭 h𝔭n).symm

def rootsOfUnityEquivQuot {K : Type u} [Field K] [CharZero K] [NumberField K] {n : ℕ}
    [NeZero n] {ζ : K} (hζ : IsPrimitiveRoot ζ n)
    (𝔭 : Ideal (𝓞 K)) (h𝔭 : 𝔭.IsMaximal)
    (h𝔭n : ¬ Ideal.span {(n : 𝓞 K)} ≤ 𝔭) :
    rootsOfUnity n (𝓞 K) ≃* rootsOfUnity n (𝓞 K ⧸ 𝔭) :=
  MulEquiv.ofBijective (reduceRootsOfUnity 𝔭 n) <| by
    apply (Nat.bijective_iff_injective_and_card _).mpr
    exact ⟨fun _ _ h ↦ rootsOfUnityMapQuot_injective hζ h𝔭 h𝔭n (congrArg Subtype.val h),
      natCard_rootsOfUnity_eq hζ 𝔭 h𝔭 h𝔭n⟩

@[simp]
theorem rootsOfUnityEquivQuot_apply {K : Type u} [Field K] [CharZero K] [NumberField K] {n : ℕ}
    [NeZero n] {ζ : K} (hζ : IsPrimitiveRoot ζ n) (𝔭 : Ideal (𝓞 K)) (h𝔭 : 𝔭.IsMaximal)
    (h𝔭n : ¬ Ideal.span {(n : 𝓞 K)} ≤ 𝔭) (a : rootsOfUnity n (𝓞 K)) :
    ((rootsOfUnityEquivQuot hζ 𝔭 h𝔭 h𝔭n a : (𝓞 K ⧸ 𝔭)ˣ)) =
      Ideal.rootsOfUnityMapQuot 𝔭 n a := rfl

end NumberField
