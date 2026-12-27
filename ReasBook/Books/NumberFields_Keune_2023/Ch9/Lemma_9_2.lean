/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch9.Lemma_9_2_Trace
public import NumberFields_Keune_2023.Ch9.Lemma_9_2_Action
public import Mathlib.Tactic
public import Mathlib.NumberTheory.NumberField.Discriminant.Different
public import NumberFields_Keune_2023.Ch7.Definition_7_109
public import Mathlib.FieldTheory.Galois.Abelian
public import Mathlib.NumberTheory.NumberField.Discriminant.Basic
public import Mathlib.RingTheory.Unramified.Locus

/-! # Lemma 9.1 · Keune, *Number Fields* -/

@[expose] public section

universe u v

namespace NumberFieldText.Ch9

open scoped NumberField

/-- The only ramified rational prime in K is p. -/
def onlyPrimeRamifies (K : Type u) [Field K] [NumberField K] (p : ℕ) : Prop :=
  ∀ q : ℕ, q.Prime →
    ((¬ Algebra.IsUnramifiedIn (𝓞 K) (Ideal.span ({(q : ℤ)} : Set ℤ))) ↔ q = p)

open Ideal
variable (K : Type*) [Field K] [NumberField K]
lemma discr_of_bounds (p : ℕ) [Fact p.Prime]
    (hRam : onlyPrimeRamifies K p)
    (P : Ideal (𝓞 K)) [P.IsMaximal]
    (hP : Ideal.span ({(p : 𝓞 K)} : Set (𝓞 K)) = P ^ p)
    (hn : Ideal.absNorm P = p)
    (hsq : IsSquare (NumberField.discr K))
    (lo : P ^ 2 * differentIdeal ℤ (𝓞 K) ≤
      Ideal.span ({((p ^ 2 : ℕ) : 𝓞 K)} : Set (𝓞 K)))
    (hi : ¬ (differentIdeal ℤ (𝓞 K) ≤
      Ideal.span ({((p ^ 2 : ℕ) : 𝓞 K)} : Set (𝓞 K)))) :
    NumberField.discr K = (p : ℤ) ^ (2 * (p - 1)) := by
  have hp : p.Prime := Fact.out
  have hp2 : 2 ≤ p := hp.two_le
  let D : Ideal (𝓞 K) := differentIdeal ℤ (𝓞 K)
  let N : ℕ := (NumberField.discr K).natAbs
  have hnorm : Ideal.absNorm D = N :=
    NumberField.absNorm_differentIdeal K (𝓞 K)
  obtain ⟨z, hz⟩ := hsq
  have hnonneg : 0 ≤ NumberField.discr K := by
    rw [hz]
    exact mul_self_nonneg z
  have hcast : (N : ℤ) = NumberField.discr K := by
    dsimp only [N]
    rw [Int.natCast_natAbs, abs_of_nonneg hnonneg]
  have hunique : ∀ {q : ℕ}, q.Prime → q ∣ N → q = p := by
    intro q hq hqN
    have hqd : (q : ℤ) ∣ NumberField.discr K := by
      rw [← hcast]
      exact_mod_cast hqN
    apply (hRam q hq).mp
    intro hu
    exact ((NumberField.not_dvd_discr_iff_isUnramifiedIn K (𝓞 K)
      (Nat.prime_iff_prime_int.mp hq)).mpr hu) hqd
  have hN0 : N ≠ 0 := by
    intro hzero
    obtain ⟨q, hqge, hq⟩ := Nat.exists_infinite_primes (p + 1)
    have heq : q = p := hunique hq (by rw [hzero]; exact dvd_zero q)
    omega
  let d : ℕ := N.primeFactorsList.length
  have hNd : N = p ^ d :=
    Nat.eq_prime_pow_of_unique_prime_dvd hN0 hunique
  have hspan (n : ℕ) :
      Ideal.span ({((p ^ n : ℕ) : 𝓞 K)} : Set (𝓞 K)) = P ^ (p * n) := by
    rw [Nat.cast_pow, pow_mul, ← hP]
    simp only [Ideal.span_singleton_pow]
  have hP0 : P ≠ ⊥ := by
    intro hbot
    have hzero : p = 0 := by
      rw [← hn, hbot]
      simp
    exact hp.ne_zero hzero
  have hPprime : Prime P :=
    (Ideal.prime_iff_isPrime hP0).mpr (inferInstance : P.IsPrime)
  have hDdvd : D ∣ P ^ (p * d) := by
    rw [← hspan d, Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem]
    rw [← hNd, ← hnorm]
    exact Ideal.absNorm_mem D
  obtain ⟨i, _hi, hassoc⟩ :=
    (dvd_prime_pow hPprime (p * d)).mp hDdvd
  have hDi : D = P ^ i := by
    apply le_antisymm
    · exact Ideal.dvd_iff_le.mp hassoc.symm.dvd
    · exact Ideal.dvd_iff_le.mp hassoc.dvd
  have hNi : N = p ^ i := by
    rw [← hnorm, hDi, map_pow, hn]
  have hid : i = d := by
    apply (pow_right_strictMono₀ hp.one_lt).injective
    exact hNi.symm.trans hNd
  have hDd : D = P ^ d := by
    rw [hDi, hid]
  change P ^ 2 * D ≤ _ at lo
  change ¬ (D ≤ _) at hi
  rw [hDd, hspan 2, ← pow_add] at lo
  rw [hDd, hspan 2] at hi
  have hlower : 2 * p ≤ 2 + d := by
    have hdvd : P ^ (p * 2) ∣ P ^ (2 + d) :=
      Ideal.dvd_iff_le.mpr lo
    have hndvd : Ideal.absNorm (P ^ (p * 2)) ∣
        Ideal.absNorm (P ^ (2 + d)) :=
      map_dvd Ideal.absNorm hdvd
    rw [map_pow, map_pow, hn] at hndvd
    have hle : p ^ (p * 2) ≤ p ^ (2 + d) :=
      Nat.le_of_dvd (pow_pos hp.pos _) hndvd
    have hexp : p * 2 ≤ 2 + d :=
      (pow_le_pow_iff_right₀ hp.one_lt).mp hle
    omega
  have hupper : d < 2 * p := by
    by_contra! hge
    apply hi
    apply Ideal.dvd_iff_le.mp
    exact pow_dvd_pow P (by omega : p * 2 ≤ d)
  have hsquareN : N = z.natAbs ^ 2 := by
    dsimp only [N]
    rw [hz, Int.natAbs_mul, pow_two]
  have heven : d = 2 * z.natAbs.factorization p := by
    have heq : p ^ d = z.natAbs ^ 2 := hNd.symm.trans hsquareN
    have hf := congrArg (fun n : ℕ => n.factorization p) heq
    simp only [Nat.factorization_pow, Finsupp.smul_apply,
      smul_eq_mul, hp.factorization_self, mul_one] at hf
    exact hf
  have hd : d = 2 * (p - 1) := by omega
  rw [← hcast, hNd, hd, Nat.cast_pow]

lemma trace_precise (K : Type*) [Field K] [NumberField K] [IsGalois ℚ K]
    (p : ℕ) [Fact p.Prime] (P : Ideal (𝓞 K)) [P.IsMaximal]
    (hdeg : Module.finrank ℚ K = p)
    (hP : Ideal.span ({(p : 𝓞 K)} : Set (𝓞 K)) = P ^ p)
    (σ : Gal(K/ℚ)) (hs : σ ≠ 1)
    (d : ℕ) (hd : σ ∈ (P ^ (d + 1)).inertia Gal(K/ℚ))
    (n : ℕ) (hn : 0 < n) (x : 𝓞 K) (hx : x ∈ P ^ n)
    (m : ℕ) (hm1 : m ≤ n + d) (hm2 : p + m ≤ n + (p - 1) * d) :
    (Algebra.intTrace ℤ (𝓞 K) x : 𝓞 K) - (p : 𝓞 K) * x ∈ P ^ (p + m) := by
  have hall : ∀ j : ℕ, 0 < j →
      ((actAdd (𝓞 K) σ - 1) ^ j) x ∈ P ^ m := by
    intro j hj
    have hjd : d ≤ j * d := by
      simpa only [one_mul] using Nat.mul_le_mul_right d (show 1 ≤ j from hj)
    have hle : P ^ (n + j * d) ≤ P ^ m :=
      Ideal.pow_le_pow_right (by omega)
    exact hle (raise_iterate P σ d hd n hn x hx j)
  have hc := trace_congr (P ^ m) p (actAdd (𝓞 K) σ) x hall
  rw [hP, ← pow_add] at hc
  have hle : P ^ (n + (p - 1) * d) ≤ P ^ (p + m) :=
    Ideal.pow_le_pow_right hm2
  have hlast : ((actAdd (𝓞 K) σ - 1) ^ (p - 1)) x ∈ P ^ (p + m) :=
    hle (raise_iterate P σ d hd n hn x hx (p - 1))
  rw [cyclic_trace K p hdeg σ hs x]
  simpa only [sub_add_cancel] using (P ^ (p + m)).add_mem hc hlast

lemma trace_low (K : Type*) [Field K] [NumberField K] [IsGalois ℚ K]
    (p : ℕ) [Fact p.Prime] (P : Ideal (𝓞 K)) [P.IsMaximal]
    (hdeg : Module.finrank ℚ K = p)
    (hP : Ideal.span ({(p : 𝓞 K)} : Set (𝓞 K)) = P ^ p) :
    ∀ x ∈ P ^ 2, ((p ^ 2 : ℕ) : ℤ) ∣ Algebra.intTrace ℤ (𝓞 K) x := by
  intro x hx
  have hp : Nat.Prime p := Fact.out
  have hp2 : 2 ≤ p := hp.two_le
  obtain ⟨σ, hs⟩ := nontrivial_aut K p hdeg
  have hd : σ ∈ (P ^ (1 + 1)).inertia Gal(K/ℚ) := by
    change σ ∈ (P ^ 2).inertia Gal(K/ℚ)
    rw [wild_all K p P hdeg hP]
    exact Subgroup.mem_top σ
  have ht := trace_precise K p P hdeg hP σ hs 1 hd 2 (by decide) x hx 1
    (by decide) (by omega)
  have hpP : (p : 𝓞 K) ∈ P ^ p := by
    rw [← hP]
    exact Ideal.subset_span (Set.mem_singleton _)
  have hpx2 : (p : 𝓞 K) * x ∈ P ^ (p + 2) := by
    rw [pow_add]
    exact Ideal.mul_mem_mul hpP hx
  have hle : P ^ (p + 2) ≤ P ^ (p + 1) :=
    Ideal.pow_le_pow_right (by omega)
  have hpx : (p : 𝓞 K) * x ∈ P ^ (p + 1) := hle hpx2
  apply int_in_high K p P hP (Algebra.intTrace ℤ (𝓞 K) x)
  simpa only [sub_add_cancel] using (P ^ (p + 1)).add_mem ht hpx

lemma trace_high (K : Type*) [Field K] [NumberField K] [IsGalois ℚ K]
    (p : ℕ) [Fact p.Prime] (hdeg : Module.finrank ℚ K = p) :
    ¬ (differentIdeal ℤ (𝓞 K) ≤
      Ideal.span ({((p ^ 2 : ℕ) : 𝓞 K)} : Set (𝓞 K))) := by
  intro h
  have hp : Nat.Prime p := Fact.out
  have hp2 : 2 ≤ p := hp.two_le
  have hm : 0 < p ^ 2 := pow_pos hp.pos 2
  have hall := (trace_iff K (⊤ : Ideal (𝓞 K)) (p ^ 2) hm).mpr
    (by simpa using h)
  have hd := hall (1 : 𝓞 K) (by simp)
  have ht : Algebra.intTrace ℤ (𝓞 K) 1 = (p : ℤ) := by
    rw [Algebra.intTrace_eq_trace, ← map_one (algebraMap ℤ (𝓞 K)), Algebra.trace_algebraMap]
    simp [NumberField.RingOfIntegers.rank, hdeg]
  rw [ht] at hd
  have hdNat : p ^ 2 ∣ p := by exact_mod_cast hd
  have hle : p ^ 2 ≤ p := Nat.le_of_dvd hp.pos hdNat
  nlinarith

lemma inertia_three (K : Type*) [Field K] [NumberField K] [IsGalois ℚ K]
    (p : ℕ) [Fact p.Prime] (hodd : Odd p)
    (P : Ideal (𝓞 K)) [P.IsMaximal]
    (hdeg : Module.finrank ℚ K = p)
    (hP : Ideal.span ({(p : 𝓞 K)} : Set (𝓞 K)) = P ^ p) :
    (P ^ 3).inertia Gal(K/ℚ) = ⊥ := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hp3 : 3 ≤ p := by
    obtain ⟨k, hk⟩ := hodd
    omega
  have hpow : ∀ (a b : ℕ), a ≤ b → P ^ b ≤ P ^ a := by
    intro a b hab
    obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hab
    rw [pow_add]
    exact Ideal.mul_le.mpr (fun u hu v _ => Ideal.mul_mem_right v _ hu)
  refine le_bot_iff.mp ?_
  intro σ hσ
  change σ = 1
  by_contra hs
  obtain ⟨x, hx, hx2⟩ := small_uniformizer K P
  have hd : σ ∈ (P ^ (2 + 1)).inertia Gal(K/ℚ) := hσ
  have hx1 : x ∈ P ^ (1 : ℕ) := by
    simpa only [pow_one] using hx
  have ht := trace_precise K p P hdeg hP σ hs 2 hd 1 (by omega)
    x hx1 2 (by omega) (by omega)
  have hpmem : (p : 𝓞 K) ∈ P ^ p := by
    rw [← hP]
    exact Ideal.subset_span (Set.mem_singleton _)
  have hpx1 : (p : 𝓞 K) * x ∈ P ^ (p + 1) := by
    rw [pow_add]
    exact Ideal.mul_mem_mul hpmem hx1
  have ht1 : (Algebra.intTrace ℤ (𝓞 K) x : 𝓞 K) ∈ P ^ (p + 1) := by
    have h := (P ^ (p + 1)).add_mem
      (hpow (p + 1) (p + 2) (by omega) ht) hpx1
    simpa only [sub_add_cancel] using h
  obtain ⟨a, ha⟩ := int_in_high K p P hP (Algebra.intTrace ℤ (𝓞 K) x) ht1
  have ht2 : (Algebra.intTrace ℤ (𝓞 K) x : 𝓞 K) ∈ P ^ (p + 2) := by
    apply hpow (p + 2) (p + p) (by omega)
    rw [ha, Int.cast_mul, Int.cast_natCast, Nat.cast_pow, pow_two, pow_add]
    exact Ideal.mul_mem_right _ _ (Ideal.mul_mem_mul hpmem hpmem)
  have hpx2 : (p : 𝓞 K) * x ∈ P ^ (p + 2) := by
    have h := (P ^ (p + 2)).sub_mem ht2 ht
    simpa only [sub_sub_cancel] using h
  exact hx2 (cancel_p K p P hP x 2 hpx2)

/-- In the cyclic degree-p extension ramified only at p, the second
ramification group is trivial and the discriminant is p^(2(p−1)). -/
theorem secondRamificationGroup_discr_of_onlyPrimeRamifies
    (K : Type u) [Field K] [NumberField K] [IsAbelianGalois ℚ K]
    (p : ℕ) [Fact p.Prime] (hp : Odd p) (hdeg : Module.finrank ℚ K = p)
    (hRam : onlyPrimeRamifies K p) (P : Ideal (𝓞 K)) [P.IsMaximal]
    (hP : Ideal.span ({(p : 𝓞 K)} : Set (𝓞 K)) = P ^ p) :
    (P ^ 3).inertia (K ≃ₐ[ℚ] K) = ⊥ ∧
      NumberField.discr K = (p : ℤ) ^ (2 * (p - 1)) := by
  refine ⟨inertia_three K p hp P hdeg hP, ?_⟩
  apply discr_of_bounds K p hRam P hP (normP K p P hdeg hP)
    (discr_square_odd K (by rw [hdeg]; exact hp)) _ (trace_high K p hdeg)
  exact (trace_iff K (P ^ 2) (p ^ 2) (pow_pos (Fact.out : p.Prime).pos 2)).mp
    (trace_low K p P hdeg hP)

end NumberFieldText.Ch9
