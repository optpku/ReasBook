/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import Mathlib.NumberTheory.NumberField.CMField
public import Mathlib.RingTheory.RootsOfUnity.Complex
public import Mathlib.Tactic
public import Mathlib.NumberTheory.NumberField.ExistsRamified
public import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic
public import Mathlib.NumberTheory.NumberField.Discriminant.Basic
public import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
public import Mathlib.NumberTheory.NumberField.Discriminant.Different
public import NumberFields_Keune_2023.Ch9.Notation_9_168_RealCyclotomicField
public import NumberFields_Keune_2023.Ch9.Proposition_9_7_Ramification

@[expose] public section

noncomputable section

universe u

namespace NumberField

abbrev realCyclotomicPow (r : ℕ) : Subfield (CyclotomicField (2 ^ (r + 2)) ℚ) :=
  maximalRealSubfield (CyclotomicField (2 ^ (r + 2)) ℚ)

set_option backward.isDefEq.respectTransparency false

set_option maxHeartbeats 1400000 in
private lemma real_pow_cm (r : ℕ) :
    IsCMField (CyclotomicField (2 ^ (r+2)) ℚ) := by
  let L := CyclotomicField (2 ^ (r+2)) ℚ
  letI : IsCyclotomicExtension {2 ^ (r+2)} ℚ L := CyclotomicField.isCyclotomicExtension _ _
  have hn : 2 < 2^(r+2) := by
    simpa using Nat.pow_lt_pow_right (by decide : 1 < 2) (show 1 < r+2 by omega)
  exact IsCyclotomicExtension.Rat.isCMField L (S := {2^(r+2)})
    ⟨_, Set.mem_singleton _, hn⟩

set_option maxHeartbeats 1400000 in
private lemma real_aut_inj (K E : Type*) [Field K] [Field E]
    [Algebra K E] (y : E)
    (hy : Algebra.adjoin K ({y} : Set E) = ⊤) :
    Function.Injective (fun σ : Gal(E/K) => σ y) := by
  intro σ τ he
  apply AlgEquiv.ext
  intro z
  have hz : z ∈ Algebra.adjoin K ({y} : Set E) := by
    rw [hy]
    exact Algebra.mem_top
  induction hz using Algebra.adjoin_induction with
  | mem w hw =>
      obtain rfl := Set.mem_singleton_iff.mp hw
      exact he
  | algebraMap r =>
      rw [AlgEquiv.commutes, AlgEquiv.commutes]
  | add u v _ _ hu hv =>
      rw [map_add, map_add, hu, hv]
  | mul u v _ _ hu hv =>
      rw [map_mul, map_mul, hu, hv]

set_option maxHeartbeats 1400000 in
open IsCMField in
lemma real_generator_local (L : Type*) [Field L] [NumberField L] [IsCMField L]
    (n : ℕ) [NeZero n] [IsCyclotomicExtension {n} ℚ L] (ζ : L)
    (hζ : IsPrimitiveRoot ζ n) :
    (realCyclotomicField L ζ).toSubfield = maximalRealSubfield L := by
  let F := realCyclotomicField L ζ
  let M : IntermediateField ℚ L :=
    (maximalRealSubfield L).toIntermediateField (fun q => by
      rw [mem_maximalRealSubfield_iff]
      intro φ
      simp)
  have hconj : complexConj L ζ = ζ⁻¹ := by
    let φ : L →+* ℂ := Classical.choice inferInstance
    apply φ.injective
    rw [complexEmbedding_complexConj, map_inv₀]
    exact (Complex.inv_eq_conj
      (Complex.norm_eq_one_of_pow_eq_one (by rw [← map_pow,hζ.pow_eq_one,map_one]) (NeZero.ne n))).symm
  have hle : F ≤ M := by
    apply IntermediateField.adjoin_le_iff.mpr
    rw [Set.singleton_subset_iff]
    change ζ + ζ⁻¹ ∈ maximalRealSubfield L
    rw [← complexConj_eq_self_iff, map_add, map_inv₀, hconj, inv_inv, add_comm]
  refine congrArg (fun T : IntermediateField ℚ L => T.toSubfield) (show F = M from le_antisymm hle ?_)
  intro x hx
  letI : IsAbelianGalois ℚ L := IsCyclotomicExtension.isAbelianGalois {n} ℚ L
  letI : IsGalois F L := IsGalois.tower_top_of_isGalois ℚ F L
  have hh : x ∈ (⊥ : IntermediateField F L) := by
    apply (IsGalois.mem_bot_iff_fixed x).mpr
    intro σ
    have hf : σ (ζ + ζ⁻¹) = ζ + ζ⁻¹ :=
      σ.commutes (⟨ζ + ζ⁻¹, IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton _)⟩ : F)
    have h0 := hζ.ne_zero (NeZero.ne n)
    have hs : (σ ζ - ζ) * (σ ζ - ζ⁻¹) = 0 := by
      rw [map_add,map_inv₀] at hf
      have hz := congrArg (fun z : L => z * σ ζ) hf
      simp only [add_mul,inv_mul_cancel₀ ((map_ne_zero σ).mpr h0)] at hz
      linear_combination hz + (mul_inv_cancel₀ h0)
    have hu : Algebra.adjoin ℚ ({ζ} : Set L) = ⊤ :=
      IsCyclotomicExtension.adjoin_primitive_root_eq_top hζ
    have hi : Function.Injective (fun τ : Gal(L/ℚ) => τ ζ) :=
      real_aut_inj ℚ L ζ hu
    rcases mul_eq_zero.mp hs with h|h
    · have hσ : σ.restrictScalars ℚ = 1 := hi (show σ ζ = ζ from sub_eq_zero.mp h)
      exact DFunLike.congr_fun hσ x
    · have hσ : σ.restrictScalars ℚ = (complexConj L).restrictScalars ℚ :=
        hi ((sub_eq_zero.mp h).trans hconj.symm)
      exact (DFunLike.congr_fun hσ x).trans ((complexConj_eq_self_iff L x).mpr hx)
  obtain ⟨z,rfl⟩ := IntermediateField.mem_bot.mp hh
  exact z.2

theorem realCyclotomicField_eq_realCyclotomicPow (r : ℕ) (hr : 0 < r)
    (ζ : CyclotomicField (2 ^ (r + 2)) ℚ) (hζ : IsPrimitiveRoot ζ (2 ^ (r + 2))) :
    (realCyclotomicField (CyclotomicField (2 ^ (r + 2)) ℚ) ζ).toSubfield =
      realCyclotomicPow r := by
  letI := real_pow_cm r
  exact real_generator_local _ _ ζ hζ

set_option maxHeartbeats 1400000 in
theorem realCyclotomicPow_finrank (r : ℕ) (hr : 0 < r) :
    Module.finrank ℚ (realCyclotomicPow r) = 2 ^ r :=
  by
    let L := CyclotomicField (2^(r+2)) ℚ
    letI : IsCyclotomicExtension {2 ^ (r+2)} ℚ L := CyclotomicField.isCyclotomicExtension _ _
    letI : IsCMField L := real_pow_cm r
    have hd : Module.finrank ℚ L = 2 ^ r * 2 := by
      rw [IsCyclotomicExtension.finrank L (Polynomial.cyclotomic.irreducible_rat
        (NeZero.pos (2^(r+2)))), Nat.totient_prime_pow Nat.prime_two (by omega)]
      simp [pow_succ]
    have he := Module.finrank_mul_finrank ℚ (maximalRealSubfield L) L
    rw [Algebra.IsQuadraticExtension.finrank_eq_two (maximalRealSubfield L) L,hd] at he
    exact Nat.mul_right_cancel (by decide : 0 < 2) he

theorem realCyclotomicPow_isRealAbelianOfDegree (r : ℕ) (hr : 0 < r) :
    IsRealAbelianOfDegree (realCyclotomicPow r) r :=
  by
    let L := CyclotomicField (2^(r+2)) ℚ
    letI : IsCyclotomicExtension {2 ^ (r+2)} ℚ L := CyclotomicField.isCyclotomicExtension _ _
    letI : IsAbelianGalois ℚ L := IsCyclotomicExtension.isAbelianGalois {2^(r+2)} ℚ L
    exact ⟨IsAbelianGalois.tower_bot ℚ (maximalRealSubfield L) L,
      inferInstance,realCyclotomicPow_finrank r hr⟩

set_option maxHeartbeats 1400000 in
theorem realCyclotomicPow_onlyTwoRamifiesIn (r : ℕ) (hr : 0 < r) :
    OnlyTwoRamifiesIn (realCyclotomicPow r) :=
  by
    let L := CyclotomicField (2^(r+2)) ℚ
    let E := maximalRealSubfield L
    letI : IsCyclotomicExtension {2 ^ (r+2)} ℚ L := CyclotomicField.isCyclotomicExtension _ _
    have h : CountNotUnramifiedIn E := by
      intro q hq hne
      have hqz := Nat.prime_iff_prime_int.mp hq
      apply (not_dvd_discr_iff_isUnramifiedIn E (𝓞 E) hqz).mp
      intro he
      have hd := he.trans (discr_dvd_discr E L)
      rw [IsCyclotomicExtension.Rat.discr_prime_pow (p := 2) (k := r+2)] at hd
      rcases hqz.dvd_or_dvd hd with h1|h2
      · exact hqz.not_dvd_one (by simpa using hqz.dvd_of_dvd_pow h1)
      · exact hne ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp
          (Int.natCast_dvd_natCast.mp (hqz.dvd_of_dvd_pow h2)))
    have hn : Module.finrank ℚ E ≠ 1 :=
      (realCyclotomicPow_finrank r hr).trans_ne (ne_of_gt (one_lt_pow₀ (by decide) hr.ne'))
    obtain ⟨q,hq,hbad⟩ := NumberField.exists_not_isUnramifiedIn (K := E) (𝒪 := 𝓞 E) hn
    have he : q = 2 := Classical.byContradiction fun hne => hbad (h q hq hne)
    subst q
    exact ⟨h, (ramifies_iff_not_isUnramifiedIn 2 E).mpr hbad⟩

end NumberField
