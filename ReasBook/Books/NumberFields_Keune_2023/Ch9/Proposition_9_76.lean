/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import Mathlib.NumberTheory.DirichletCharacter.Basic
public import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
public import Mathlib.NumberTheory.NumberField.Cyclotomic.Galois
public import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
public import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-! # Proposition 9.38 · Keune, *Number Fields* -/

public section

noncomputable section

universe u

namespace NumberField

variable (N : ℕ) [NeZero N] (L : Type u) [Field L] [NumberField L]
  [IsCyclotomicExtension {N} ℚ L] [IsAbelianGalois ℚ L]

theorem IsTotallyReal.iff_forall_even_char (K : IntermediateField ℚ L) :
    IsTotallyReal K ↔
      ∀ χ ∈ IsCyclotomicExtension.Rat.intermediateFieldEquivSubgroupChar N L ℂ K,
        DirichletCharacter.Even (χ : DirichletCharacter ℂ N) := by
  let σ := (IsCyclotomicExtension.Rat.galEquivZMod N L).symm (-1 : (ZMod N)ˣ)
  let ζ := IsCyclotomicExtension.zeta N ℚ L
  have hζ : IsPrimitiveRoot ζ N := IsCyclotomicExtension.zeta_spec N ℚ L
  have hsigma : IsCyclotomicExtension.Rat.galEquivZMod N L σ = (-1 : (ZMod N)ˣ) :=
    (IsCyclotomicExtension.Rat.galEquivZMod N L).apply_symm_apply _
  have hσζ := IsCyclotomicExtension.Rat.galEquivZMod_apply_of_pow_eq N L σ hζ.pow_eq_one
  rw [hsigma] at hσζ
  have hpow : ((-1 : (ZMod N)ˣ) : ZMod N).val + 1 = N := by
    cases N with
    | zero => exact (NeZero.ne 0 rfl).elim
    | succ n => simpa only [Units.val_neg, Units.val_one, ZMod.val_neg_one]
  have hmul : σ ζ * ζ = 1 := by
    rw [hσζ, ← pow_succ, hpow, hζ.pow_eq_one]
  have hadj : Algebra.adjoin ℚ ({ζ} : Set L) = ⊤ := by
    exact IsCyclotomicExtension.adjoin_primitive_root_eq_top hζ
  have hconj (φ : L →+* ℂ) (x : L) : φ (σ x) = (starRingEnd ℂ) (φ x) := by
    have hx : x ∈ Algebra.adjoin ℚ ({ζ} : Set L) := by rw [hadj]; trivial
    induction hx using Algebra.adjoin_induction with
    | mem y hy =>
      rw [Set.mem_singleton_iff] at hy
      subst y
      have hpow : φ ζ ^ N = 1 := by rw [← map_pow, hζ.pow_eq_one, map_one]
      have hn : ‖φ ζ‖ = 1 := by
        exact Complex.norm_eq_one_of_pow_eq_one hpow (NeZero.ne N)
      have hnz : φ ζ ≠ 0 := by
        intro hz
        simp [hz] at hn
      have hi : φ (σ ζ) = (φ ζ)⁻¹ := by
        have hu : φ (σ ζ) * φ ζ = 1 := by rw [← map_mul, hmul, map_one]
        simpa only [mul_assoc, mul_inv_cancel₀ hnz, mul_one, one_mul] using
          congrArg (fun z : ℂ => z * (φ ζ)⁻¹) hu
      rw [hi]
      apply Complex.inv_eq_conj
      exact hn
    | algebraMap q =>
      change φ (σ (q : L)) = (starRingEnd ℂ) (φ (q : L))
      simp
    | add a b _ _ ha hb => simp only [map_add, ha, hb]
    | mul a b _ _ ha hb => simp only [map_mul, ha, hb]
  have hmem (x : L) : x ∈ maximalRealSubfield L ↔ σ x = x := by
    rw [NumberField.mem_maximalRealSubfield_iff]
    constructor
    · intro hr
      let ψ : L →ₐ[ℚ] ℂ := IsAlgClosed.lift
      let φ : L →+* ℂ := ψ.toRingHom
      apply φ.injective
      rw [hconj]
      exact hr φ
    · intro hx φ
      have hc := hconj φ x
      rw [hx] at hc
      exact hc.symm
  have hreal : IsTotallyReal K ↔ σ ∈ K.fixingSubgroup := by
    change IsTotallyReal K.toSubfield ↔ _
    rw [NumberField.isTotallyReal_iff_le_maximalRealSubfield (E := K.toSubfield),
      IntermediateField.mem_fixingSubgroup_iff]
    exact ⟨fun h x hx => (hmem x).mp (h hx), fun h x hx => (hmem x).mpr (h x hx)⟩
  have hfix : K.fixingSubgroup = OrderDual.ofDual
      ((IsCyclotomicExtension.Rat.subgroupGalEquivSubgroupChar N L ℂ).symm
        (IsCyclotomicExtension.Rat.intermediateFieldEquivSubgroupChar N L ℂ K)) := by
    exact ((IsCyclotomicExtension.Rat.subgroupGalEquivSubgroupChar N L ℂ).symm_apply_apply
      (OrderDual.toDual K.fixingSubgroup)).symm
  rw [hreal, hfix]
  change σ ∈ (IsCyclotomicExtension.Rat.subgroupGalEquivSubgroupChar N L ℂ).symm
      (OrderDual.toDual (IsCyclotomicExtension.Rat.intermediateFieldEquivSubgroupChar N L ℂ K)) ↔ _
  rw [IsCyclotomicExtension.Rat.mem_subgroupGalEquivSubgroupChar_symm_iff]
  simp only [hsigma, DirichletCharacter.Even, Units.val_neg, Units.val_one]

theorem IsTotallyReal.forall_even_char (K : IntermediateField ℚ L) (hK : IsTotallyReal K) :
    ∀ χ ∈ IsCyclotomicExtension.Rat.intermediateFieldEquivSubgroupChar N L ℂ K,
      DirichletCharacter.Even (χ : DirichletCharacter ℂ N) := by
  exact (iff_forall_even_char N L K).mp hK

theorem IsTotallyReal.of_forall_even_char (K : IntermediateField ℚ L)
    (h : ∀ χ ∈ IsCyclotomicExtension.Rat.intermediateFieldEquivSubgroupChar N L ℂ K,
      DirichletCharacter.Even (χ : DirichletCharacter ℂ N)) :
    IsTotallyReal K := by
  exact (iff_forall_even_char N L K).mpr h

theorem IsTotallyReal.iff_le_maximalRealSubfield (K : IntermediateField ℚ L) :
    IsTotallyReal K ↔ K.toSubfield ≤ maximalRealSubfield L := by
  exact NumberField.isTotallyReal_iff_le_maximalRealSubfield (E := K.toSubfield)

end NumberField
