/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch16.Definition_16_62_ResiduePower
public import NumberFields_Keune_2023.Ch16.Lemma_16_61
public import Mathlib.NumberTheory.NumberField.Ideal.Basic
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import Mathlib.RingTheory.Ideal.Quotient.Operations

@[expose] public section

noncomputable section

universe u

open scoped NumberField

namespace NumberField

theorem PowerResidueSymbol.pow_mem_rootsOfUnity {K : Type u} [Field K] [CharZero K]
    [NumberField K] {n : ℕ} [NeZero n] (𝔭 : Ideal (𝓞 K)) (h𝔭 : 𝔭.IsMaximal)
    (h𝔭n : ¬ Ideal.span {(n : 𝓞 K)} ≤ 𝔭) (hN : n ∣ Ideal.absNorm 𝔭 - 1)
    (α : (𝓞 K)ˣ) :
    IsUnit (Units.map (Ideal.Quotient.mk 𝔭).toMonoidHom α ^ ((Ideal.absNorm 𝔭 - 1) / n)) := Group.isUnit _

theorem PowerResidueSymbol.pow_residue_mem_rootsOfUnity {K : Type u} [Field K] [CharZero K]
    [NumberField K] {n : ℕ} [NeZero n] (𝔭 : Ideal (𝓞 K)) (h𝔭 : 𝔭.IsMaximal)
    (h𝔭n : ¬ Ideal.span {(n : 𝓞 K)} ≤ 𝔭) (hN : n ∣ Ideal.absNorm 𝔭 - 1)
    (α : (𝓞 K)ˣ) :
    Units.map (Ideal.Quotient.mk 𝔭).toMonoidHom α ^ ((Ideal.absNorm 𝔭 - 1) / n) ∈
      rootsOfUnity n (𝓞 K ⧸ 𝔭) := by
  let x := residuePowerResidueQuot 𝔭 h𝔭 h𝔭n hN α
  have hx : (x : (𝓞 K ⧸ 𝔭)ˣ) =
      Units.map (Ideal.Quotient.mk 𝔭).toMonoidHom α ^ ((Ideal.absNorm 𝔭 - 1) / n) :=
    Units.ext (by exact residuePowerResidueQuot_coe 𝔭 h𝔭 h𝔭n hN α)
  rw [← hx]
  exact x.property

/-- The element of `μ_n(𝓞 K)` whose unit part is the algebraic integer `ζ.toInteger`, which is
again a primitive `n`-th root of unity. -/
def rootsOfUnityOfPrimitiveRoot {K : Type u} [Field K] [CharZero K] [NumberField K] {n : ℕ}
    [NeZero n] {ζ : K} (hζ : IsPrimitiveRoot ζ n) : rootsOfUnity n (𝓞 K) :=
  ⟨(hζ.toInteger_isPrimitiveRoot.isUnit (NeZero.ne n)).unit,
    (mem_rootsOfUnity _ _).mpr (Units.ext hζ.toInteger_isPrimitiveRoot.pow_eq_one)⟩

/-- The unit part of `rootsOfUnityOfPrimitiveRoot` is the algebraic integer `ζ.toInteger`. -/
theorem rootsOfUnityOfPrimitiveRoot_coe {K : Type u} [Field K] [CharZero K] [NumberField K]
    {n : ℕ} [NeZero n] {ζ : K} (hζ : IsPrimitiveRoot ζ n) :
    ((rootsOfUnityOfPrimitiveRoot hζ : (𝓞 K)ˣ) : 𝓞 K) = hζ.toInteger := IsUnit.unit_spec _

/-- The primitive-root comparison `μ_n(𝓞 K) ≃* μ_n(K)` obtained by viewing an algebraic integer
as an algebraic number along the injective map `𝓞 K → K`. -/
def rootsOfUnityEquivPrimitiveRoot {K : Type u} [Field K] [CharZero K] [NumberField K] {n : ℕ}
    [NeZero n] {ζ : K} (hζ : IsPrimitiveRoot ζ n) :
    rootsOfUnity n (𝓞 K) ≃* rootsOfUnity n K :=
  rootsOfUnityEquivOfPrimitiveRoots (IsFractionRing.injective (𝓞 K) K)
    ⟨(hζ.toInteger_isPrimitiveRoot.isUnit (NeZero.ne n)).unit,
      (mem_primitiveRoots (NeZero.pos n)).mpr hζ.toInteger_isPrimitiveRoot⟩

/-- The comparison `rootsOfUnityEquivPrimitiveRoot` is the map induced by `𝓞 K → K`. -/
theorem rootsOfUnityEquivPrimitiveRoot_apply {K : Type u} [Field K] [CharZero K] [NumberField K]
    {n : ℕ} [NeZero n] {ζ : K} (hζ : IsPrimitiveRoot ζ n) (a : rootsOfUnity n (𝓞 K)) :
    ((rootsOfUnityEquivPrimitiveRoot hζ a : Kˣ) : K) =
      ((a : (𝓞 K)ˣ) : K) := rfl

def PowerResidueSymbol {K : Type u} [Field K] [CharZero K] [NumberField K] {n : ℕ} [NeZero n]
    {ζ : K} (hζ : IsPrimitiveRoot ζ n) (𝔭 : Ideal (𝓞 K)) (h𝔭 : 𝔭.IsMaximal)
    (h𝔭n : ¬ Ideal.span {(n : 𝓞 K)} ≤ 𝔭) (hN : n ∣ Ideal.absNorm 𝔭 - 1)
    (α : (𝓞 K)ˣ) : rootsOfUnity n K :=
  rootsOfUnityEquivPrimitiveRoot hζ
    ((rootsOfUnityEquivQuot hζ 𝔭 h𝔭 h𝔭n).symm (residuePowerResidueQuot 𝔭 h𝔭 h𝔭n hN α))

/-- The defining congruence of the `n`-th power residue symbol: the residue of `(α / 𝔭)_n` is
`ᾱ ^ ((N(𝔭) - 1) / n)`, i.e. `α ^ ((N(𝔭) - 1) / n) ≡ (α / 𝔭)_n (mod 𝔭)`. -/
theorem PowerResidueSymbol.modEq {K : Type u} [Field K] [CharZero K] [NumberField K] {n : ℕ}
    [NeZero n] {ζ : K} (hζ : IsPrimitiveRoot ζ n) (𝔭 : Ideal (𝓞 K)) (h𝔭 : 𝔭.IsMaximal)
    (h𝔭n : ¬ Ideal.span {(n : 𝓞 K)} ≤ 𝔭) (hN : n ∣ Ideal.absNorm 𝔭 - 1)
    (α : (𝓞 K)ˣ) :
    Ideal.rootsOfUnityMapQuot 𝔭 n ((rootsOfUnityEquivPrimitiveRoot hζ).symm
        (PowerResidueSymbol hζ 𝔭 h𝔭 h𝔭n hN α)) =
      (Ideal.Quotient.mk 𝔭 (α : 𝓞 K)) ^ ((Ideal.absNorm 𝔭 - 1) / n) := by
  rw [← rootsOfUnityEquivQuot_apply hζ 𝔭 h𝔭 h𝔭n]
  simp only [PowerResidueSymbol, MulEquiv.symm_apply_apply, MulEquiv.apply_symm_apply]
  exact residuePowerResidueQuot_coe 𝔭 h𝔭 h𝔭n hN α

/-- The underlying value in `K` of the `n`-th power residue symbol is the algebraic integer in
`𝓞 K` carried across the primitive-root comparison. -/
theorem PowerResidueSymbol.apply {K : Type u} [Field K] [CharZero K] [NumberField K] {n : ℕ}
    [NeZero n] {ζ : K} (hζ : IsPrimitiveRoot ζ n) (𝔭 : Ideal (𝓞 K)) (h𝔭 : 𝔭.IsMaximal)
    (h𝔭n : ¬ Ideal.span {(n : 𝓞 K)} ≤ 𝔭) (hN : n ∣ Ideal.absNorm 𝔭 - 1)
    (α : (𝓞 K)ˣ) :
    ((PowerResidueSymbol hζ 𝔭 h𝔭 h𝔭n hN α : Kˣ) : K) =
      (((rootsOfUnityEquivPrimitiveRoot hζ).symm
        (PowerResidueSymbol hζ 𝔭 h𝔭 h𝔭n hN α) : (𝓞 K)ˣ) : K) := by
  simpa only [MulEquiv.apply_symm_apply] using
    rootsOfUnityEquivPrimitiveRoot_apply hζ
      ((rootsOfUnityEquivPrimitiveRoot hζ).symm (PowerResidueSymbol hζ 𝔭 h𝔭 h𝔭n hN α))

/-- The `n`-th power residue symbol is an `n`-th root of unity: `(α / 𝔭)_n ^ n = 1`. -/
theorem PowerResidueSymbol.pow_eq_one {K : Type u} [Field K] [CharZero K] [NumberField K]
    {n : ℕ} [NeZero n] {ζ : K} (hζ : IsPrimitiveRoot ζ n) (𝔭 : Ideal (𝓞 K))
    (h𝔭 : 𝔭.IsMaximal) (h𝔭n : ¬ Ideal.span {(n : 𝓞 K)} ≤ 𝔭)
    (hN : n ∣ Ideal.absNorm 𝔭 - 1) (α : (𝓞 K)ˣ) :
    ((PowerResidueSymbol hζ 𝔭 h𝔭 h𝔭n hN α).1 : Kˣ) ^ n = 1 :=
  (PowerResidueSymbol hζ 𝔭 h𝔭 h𝔭n hN α).2

/-- The congruence `α ^ ((N(𝔭) - 1) / n) ≡ ζ (mod 𝔭)` has the unique solution `ζ` in `μ_n`: it is
`PowerResidueSymbol hζ 𝔭 h𝔭 h𝔭n hN α`. -/
theorem PowerResidueSymbol.unique_of_mem_rootsOfUnity {K : Type u} [Field K] [CharZero K]
    [NumberField K] {n : ℕ} [NeZero n] {ζ : K} (hζ : IsPrimitiveRoot ζ n) (𝔭 : Ideal (𝓞 K))
    (h𝔭 : 𝔭.IsMaximal) (h𝔭n : ¬ Ideal.span {(n : 𝓞 K)} ≤ 𝔭)
    (hN : n ∣ Ideal.absNorm 𝔭 - 1) (α : (𝓞 K)ˣ) (ξ : rootsOfUnity n K)
    (hcongr : Ideal.rootsOfUnityMapQuot 𝔭 n
        ((rootsOfUnityEquivPrimitiveRoot hζ).symm ξ) =
      (Ideal.Quotient.mk 𝔭 (α : 𝓞 K)) ^ ((Ideal.absNorm 𝔭 - 1) / n)) :
    ξ = PowerResidueSymbol hζ 𝔭 h𝔭 h𝔭n hN α := by
  apply (rootsOfUnityEquivPrimitiveRoot hζ).symm.injective
  apply rootsOfUnityMapQuot_injective hζ h𝔭 h𝔭n
  apply Units.ext
  exact hcongr.trans (PowerResidueSymbol.modEq hζ 𝔭 h𝔭 h𝔭n hN α).symm

/-- Bidirectional specification of the `n`-th power residue symbol: an element `ξ` of `μ_n` equals
`(α / 𝔭)_n` exactly when its residue is `ᾱ ^ ((N(𝔭) - 1) / n)`. -/
theorem PowerResidueSymbol.eq_iff {K : Type u} [Field K] [CharZero K] [NumberField K] {n : ℕ}
    [NeZero n] {ζ : K} (hζ : IsPrimitiveRoot ζ n) (𝔭 : Ideal (𝓞 K)) (h𝔭 : 𝔭.IsMaximal)
    (h𝔭n : ¬ Ideal.span {(n : 𝓞 K)} ≤ 𝔭) (hN : n ∣ Ideal.absNorm 𝔭 - 1)
    (α : (𝓞 K)ˣ) (ξ : rootsOfUnity n K) :
    ξ = PowerResidueSymbol hζ 𝔭 h𝔭 h𝔭n hN α ↔
      Ideal.rootsOfUnityMapQuot 𝔭 n ((rootsOfUnityEquivPrimitiveRoot hζ).symm ξ) =
        (Ideal.Quotient.mk 𝔭 (α : 𝓞 K)) ^ ((Ideal.absNorm 𝔭 - 1) / n) :=
  ⟨fun h ↦ h.symm ▸ PowerResidueSymbol.modEq hζ 𝔭 h𝔭 h𝔭n hN α,
    PowerResidueSymbol.unique_of_mem_rootsOfUnity hζ 𝔭 h𝔭 h𝔭n hN α ξ⟩

/-- The power residue symbol of the trivial unit is `1`, i.e. `(1 / 𝔭)_n = 1`. -/
theorem PowerResidueSymbol.one {K : Type u} [Field K] [CharZero K] [NumberField K] {n : ℕ}
    [NeZero n] {ζ : K} (hζ : IsPrimitiveRoot ζ n) (𝔭 : Ideal (𝓞 K)) (h𝔭 : 𝔭.IsMaximal)
    (h𝔭n : ¬ Ideal.span {(n : 𝓞 K)} ≤ 𝔭) (hN : n ∣ Ideal.absNorm 𝔭 - 1) :
    PowerResidueSymbol hζ 𝔭 h𝔭 h𝔭n hN (1 : (𝓞 K)ˣ) = 1 := by
  symm
  apply PowerResidueSymbol.unique_of_mem_rootsOfUnity
  simp

/-- The residue class of an element `α ∈ 𝓞 K` not in the maximal ideal `𝔭` is a nonzero residue. -/
theorem quotient_mk_ne_zero {K : Type u} [Field K] [CharZero K] [NumberField K]
    (𝔭 : Ideal (𝓞 K)) (α : 𝓞 K) (hα𝔭 : α ∉ 𝔭) : Ideal.Quotient.mk 𝔭 α ≠ 0 :=
  fun h ↦ hα𝔭 ((Ideal.Quotient.eq_zero_iff_mem).mp h)

/-- An algebraic integer outside a maximal ideal determines a unit of the residue field. -/
def unitOfNotMem {K : Type u} [Field K] [CharZero K] [NumberField K]
    (𝔭 : Ideal (𝓞 K)) (h𝔭 : 𝔭.IsMaximal) (α : 𝓞 K) (hα𝔭 : α ∉ 𝔭) :
    (𝓞 K ⧸ 𝔭)ˣ :=
  letI : Field (𝓞 K ⧸ 𝔭) := Ideal.Quotient.field 𝔭
  Units.mk0 (Ideal.Quotient.mk 𝔭 α) (quotient_mk_ne_zero 𝔭 α hα𝔭)

/-- The unit of the residue field has the same residue as `α` modulo `𝔭`. -/
theorem unitOfNotMem_apply {K : Type u} [Field K] [CharZero K] [NumberField K]
    (𝔭 : Ideal (𝓞 K)) (h𝔭 : 𝔭.IsMaximal) (α : 𝓞 K) (hα𝔭 : α ∉ 𝔭) :
    (unitOfNotMem 𝔭 h𝔭 α hα𝔭 : 𝓞 K ⧸ 𝔭) = Ideal.Quotient.mk 𝔭 α := rfl

def PowerResidueSymbolUnit {K : Type u} [Field K] [CharZero K] [NumberField K] {n : ℕ}
    [NeZero n] {ζ : K} (hζ : IsPrimitiveRoot ζ n) (𝔭 : Ideal (𝓞 K)) (h𝔭 : 𝔭.IsMaximal)
    (h𝔭n : ¬ Ideal.span {(n : 𝓞 K)} ≤ 𝔭) (hN : n ∣ Ideal.absNorm 𝔭 - 1)
    (α : 𝓞 K) (hα𝔭 : α ∉ 𝔭) : rootsOfUnity n K :=
  letI : Field (𝓞 K ⧸ 𝔭) := Ideal.Quotient.field 𝔭
  letI : Fintype (𝓞 K ⧸ 𝔭) := Fintype.ofFinite (𝓞 K ⧸ 𝔭)
  rootsOfUnityEquivPrimitiveRoot hζ ((rootsOfUnityEquivQuot hζ 𝔭 h𝔭 h𝔭n).symm
    (residuePowerResidue n (Nat.card (𝓞 K ⧸ 𝔭)) Nat.card_eq_fintype_card.symm hN
      (unitOfNotMem 𝔭 h𝔭 α hα𝔭)))

/-- On global units, the power residue symbol agrees with its restriction to global units. -/
theorem PowerResidueSymbolUnit.apply {K : Type u} [Field K] [CharZero K] [NumberField K] {n : ℕ}
    [NeZero n] {ζ : K} (hζ : IsPrimitiveRoot ζ n) (𝔭 : Ideal (𝓞 K)) (h𝔭 : 𝔭.IsMaximal)
    (h𝔭n : ¬ Ideal.span {(n : 𝓞 K)} ≤ 𝔭) (hN : n ∣ Ideal.absNorm 𝔭 - 1)
    (α : (𝓞 K)ˣ) (hα𝔭 : (α : 𝓞 K) ∉ 𝔭) :
    PowerResidueSymbolUnit hζ 𝔭 h𝔭 h𝔭n hN α hα𝔭 =
      PowerResidueSymbol hζ 𝔭 h𝔭 h𝔭n hN α := by
  have hu : unitOfNotMem 𝔭 h𝔭 (α : 𝓞 K) hα𝔭 = Units.map (Ideal.Quotient.mk 𝔭).toMonoidHom α :=
    Units.ext (unitOfNotMem_apply 𝔭 h𝔭 α hα𝔭)
  unfold PowerResidueSymbolUnit PowerResidueSymbol residuePowerResidueQuot
  rw [hu]

/-- The defining congruence for the map `α ↦ (α / 𝔭)_n` on `𝓞_K \ 𝔭`:
`α ^ ((N(𝔭) - 1) / n) ≡ (α / 𝔭)_n (mod 𝔭)`. -/
theorem PowerResidueSymbolUnit.modEq {K : Type u} [Field K] [CharZero K] [NumberField K]
    {n : ℕ} [NeZero n] {ζ : K} (hζ : IsPrimitiveRoot ζ n) (𝔭 : Ideal (𝓞 K))
    (h𝔭 : 𝔭.IsMaximal) (h𝔭n : ¬ Ideal.span {(n : 𝓞 K)} ≤ 𝔭)
    (hN : n ∣ Ideal.absNorm 𝔭 - 1) (α : 𝓞 K) (hα𝔭 : α ∉ 𝔭) :
    Ideal.rootsOfUnityMapQuot 𝔭 n ((rootsOfUnityEquivPrimitiveRoot hζ).symm
        (PowerResidueSymbolUnit hζ 𝔭 h𝔭 h𝔭n hN α hα𝔭)) =
      Ideal.Quotient.mk 𝔭 α ^ ((Ideal.absNorm 𝔭 - 1) / n) := by
  rw [← rootsOfUnityEquivQuot_apply hζ 𝔭 h𝔭 h𝔭n]
  simp only [PowerResidueSymbolUnit, MulEquiv.symm_apply_apply, MulEquiv.apply_symm_apply,
    residuePowerResidue_coe, unitOfNotMem_apply]
  rfl

/-- Uniqueness form for the map on `𝓞_K \ 𝔭`: the only `ξ ∈ μ_n` congruent to
`α ^ ((N(𝔭) - 1) / n)` modulo `𝔭` is `(α / 𝔭)_n`. -/
theorem PowerResidueSymbolUnit.unique_of_mem_rootsOfUnity {K : Type u} [Field K] [CharZero K]
    [NumberField K] {n : ℕ} [NeZero n] {ζ : K} (hζ : IsPrimitiveRoot ζ n) (𝔭 : Ideal (𝓞 K))
    (h𝔭 : 𝔭.IsMaximal) (h𝔭n : ¬ Ideal.span {(n : 𝓞 K)} ≤ 𝔭)
    (hN : n ∣ Ideal.absNorm 𝔭 - 1) (α : 𝓞 K) (hα𝔭 : α ∉ 𝔭) (ξ : rootsOfUnity n K)
    (hcongr : Ideal.rootsOfUnityMapQuot 𝔭 n
        ((rootsOfUnityEquivPrimitiveRoot hζ).symm ξ) =
      Ideal.Quotient.mk 𝔭 α ^ ((Ideal.absNorm 𝔭 - 1) / n)) :
    ξ = PowerResidueSymbolUnit hζ 𝔭 h𝔭 h𝔭n hN α hα𝔭 := by
  apply (rootsOfUnityEquivPrimitiveRoot hζ).symm.injective
  apply rootsOfUnityMapQuot_injective hζ h𝔭 h𝔭n
  apply Units.ext
  exact hcongr.trans (PowerResidueSymbolUnit.modEq hζ 𝔭 h𝔭 h𝔭n hN α hα𝔭).symm

end NumberField
