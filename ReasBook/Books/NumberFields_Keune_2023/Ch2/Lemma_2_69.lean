/-
Copyright (c) 2020 Kenji Nakagawa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kenji Nakagawa, Anne Baanen, Filippo A. E. Nuccio, Yankun Wang

Adapted in part from Mathlib.RingTheory.DedekindDomain.Ideal.Basic (mathlib v4.32.0).
The Number Fields development and adaptations are by Yankun Wang.
-/
module

public import Mathlib.RingTheory.FractionalIdeal.Inverse
public import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
public import Mathlib.RingTheory.DedekindDomain.Basic

/-! # Lemma 2.42 · Keune, *Number Fields* -/

open scoped nonZeroDivisors

@[expose] public section

universe u v

namespace FractionalIdeal

variable {R : Type u} [CommRing R] [IsDomain R] [IsNoetherianRing R] [Ring.DimensionLEOne R]
variable {K : Type v} [Field K] [Algebra R K] [IsFractionRing R K]

/- The next two arguments adapt the prime-product and inverse-ideal lemmas of
Mathlib.RingTheory.DedekindDomain.Ideal.Basic (Apache-2.0). Only the
Noetherian and dimension-one hypotheses are needed here. -/
open PrimeSpectrum Ideal in
private theorem exists_minimal_prime_product (hNF : ¬IsField R) {I M : Ideal R} (hI0 : I ≠ ⊥) (hIM : I ≤ M) [hM : M.IsMaximal] :
    ∃ Z : Multiset (PrimeSpectrum R),
      (M ::ₘ Z.map asIdeal).prod ≤ I ∧
        ¬Multiset.prod (Z.map asIdeal) ≤ I := by
  -- Let `Z` be a minimal set of prime ideals such that their product is contained in `J`.
  obtain ⟨Z₀, hZ₀⟩ := PrimeSpectrum.exists_primeSpectrum_prod_le_and_ne_bot_of_domain hNF hI0
  obtain ⟨Z, ⟨hZI, hprodZ⟩, h_eraseZ⟩ :=
    wellFounded_lt.has_min
      {Z | (Z.map asIdeal).prod ≤ I ∧ (Z.map asIdeal).prod ≠ ⊥}
      ⟨Z₀, hZ₀.1, hZ₀.2⟩
  obtain ⟨_, hPZ', hPM⟩ := hM.isPrime.multiset_prod_le.mp (hZI.trans hIM)
  -- Then in fact there is a `P ∈ Z` with `P ≤ M`.
  obtain ⟨P, hPZ, rfl⟩ := Multiset.mem_map.mp hPZ'
  classical
    have := Multiset.map_erase asIdeal (fun _ _ => PrimeSpectrum.ext) P Z
    obtain ⟨hP0, hZP0⟩ : P.asIdeal ≠ ⊥ ∧ ((Z.erase P).map asIdeal).prod ≠ ⊥ := by
      rwa [Ne, ← Multiset.cons_erase hPZ', Multiset.prod_cons, Ideal.mul_eq_bot, not_or, ←
        this] at hprodZ
    -- By maximality of `P` and `M`, we have that `P ≤ M` implies `P = M`.
    have hPM' := (P.isPrime.isMaximal hP0).eq_of_le hM.ne_top hPM
    subst hPM'
    -- By minimality of `Z`, erasing `P` from `Z` is exactly what we need.
    refine ⟨Z.erase P, ?_, ?_⟩
    · convert! hZI
      rw [this, Multiset.cons_erase hPZ']
    · refine fun h => h_eraseZ (Z.erase P) ⟨h, ?_⟩ (Multiset.erase_lt.mpr hPZ)
      exact hZP0
open Ideal in
private theorem proper_inverse_not_le_one {I : Ideal R} (hI0 : I ≠ ⊥) (hI1 : I ≠ ⊤) :
    ¬ (I : FractionalIdeal R⁰ K)⁻¹ ≤ 1 := by
  have hNF : ¬IsField R := fun h ↦ letI := h.toField; (eq_bot_or_eq_top I).elim hI0 hI1
  wlog hM : I.IsMaximal generalizing I
  · rcases I.exists_le_maximal hI1 with ⟨M, hmax, hIM⟩
    have hMbot : M ≠ ⊥ := (M.bot_lt_of_maximal hNF).ne'
    refine mt (le_trans <| inv_anti_mono ?_ ?_ ?_) (this hMbot hmax.ne_top hmax) <;>
      simpa only [coeIdeal_ne_zero, coeIdeal_le_coeIdeal]
  have hI0 : ⊥ < I := I.bot_lt_of_maximal hNF
  obtain ⟨⟨a, haI⟩, ha0⟩ := Submodule.nonzero_mem_of_bot_lt hI0
  replace ha0 : a ≠ 0 := Subtype.coe_injective.ne ha0
  let J : Ideal R := Ideal.span {a}
  have hJ0 : J ≠ ⊥ := mt Ideal.span_singleton_eq_bot.mp ha0
  have hJI : J ≤ I := I.span_singleton_le_iff_mem.2 haI
  -- Then we can find a product of prime (hence maximal) ideals contained in `J`,
  -- such that removing element `M` from the product is not contained in `J`.
  obtain ⟨Z, hle, hnle⟩ := exists_minimal_prime_product hNF hJ0 hJI
  -- Choose an element `b` of the product that is not in `J`.
  obtain ⟨b, hbZ, hbJ⟩ := SetLike.not_le_iff_exists.mp hnle
  have hnz_fa : algebraMap R K a ≠ 0 :=
    mt ((injective_iff_map_eq_zero _).mp (IsFractionRing.injective R K) a) ha0
  -- Then `b a⁻¹ : K` is in `M⁻¹` but not in `1`.
  refine Set.not_subset.2 ⟨algebraMap R K b * (algebraMap R K a)⁻¹, (mem_inv_iff ?_).mpr ?_, ?_⟩
  · exact coeIdeal_ne_zero.mpr hI0.ne'
  · rintro y₀ hy₀
    obtain ⟨y, h_Iy, rfl⟩ := (mem_coeIdeal _).mp hy₀
    rw [mul_comm, ← mul_assoc, ← map_mul]
    have h_yb : y * b ∈ J := by
      apply hle
      rw [Multiset.prod_cons]
      exact Submodule.smul_mem_smul h_Iy hbZ
    rw [Ideal.mem_span_singleton'] at h_yb
    rcases h_yb with ⟨c, hc⟩
    rw [← hc, map_mul, mul_assoc, mul_inv_cancel₀ hnz_fa, mul_one]
    apply coe_mem_one
  · refine mt (mem_one_iff _).mp ?_
    rintro ⟨x', h₂_abs⟩
    rw [← div_eq_mul_inv, eq_div_iff_mul_eq hnz_fa, ← map_mul] at h₂_abs
    have := Ideal.mem_span_singleton'.mpr ⟨x', IsFractionRing.injective R K h₂_abs⟩
    contradiction

theorem exists_notMem_one_of_ne_bot_of_noetherian {I : Ideal R} (hI0 : I ≠ ⊥) (hI1 : I ≠ ⊤) :
    ∃ c : K, c ∈ (I : FractionalIdeal R⁰ K)⁻¹ ∧ c ∉ (1 : FractionalIdeal R⁰ K) :=
  Set.not_subset.mp (proper_inverse_not_le_one hI0 hI1)

theorem not_inv_le_one_of_ne_bot_of_noetherian {I : Ideal R} (hI0 : I ≠ ⊥) (hI1 : I ≠ ⊤) :
    ¬ (I : FractionalIdeal R⁰ K)⁻¹ ≤ 1 :=
  proper_inverse_not_le_one hI0 hI1

theorem mem_inv_iff_mul_mem_one_of_noetherian {I : Ideal R} (hI0 : I ≠ ⊥) {c : K} :
    c ∈ (I : FractionalIdeal R⁰ K)⁻¹ ↔
      ∀ a ∈ I, c * algebraMap R K a ∈ (1 : FractionalIdeal R⁰ K) :=
  by
  rw [mem_inv_iff (coeIdeal_ne_zero.mpr hI0)]
  constructor
  · intro h a ha
    exact h _ (mem_coeIdeal_of_mem _ ha)
  · intro h y hy
    obtain ⟨a, ha, rfl⟩ := (mem_coeIdeal _).mp hy
    exact h a ha

end FractionalIdeal

namespace FractionalIdeal

variable {R : Type u} [CommRing R] [IsDedekindDomain R]
variable {K : Type v} [Field K] [Algebra R K] [IsFractionRing R K]

theorem exists_notMem_one_of_ne_bot_of_dedekind {I : Ideal R} (hI0 : I ≠ ⊥) (hI1 : I ≠ ⊤) :
    ∃ c : K, c ∈ (I : FractionalIdeal R⁰ K)⁻¹ ∧ c ∉ (1 : FractionalIdeal R⁰ K) :=
  FractionalIdeal.exists_notMem_one_of_ne_bot hI0 hI1

end FractionalIdeal
