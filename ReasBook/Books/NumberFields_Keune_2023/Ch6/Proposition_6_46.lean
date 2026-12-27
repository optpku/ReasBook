/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import Mathlib.RingTheory.DedekindDomain.SInteger
public import Mathlib.RingTheory.DedekindDomain.AdicValuation

/-! # Proposition 6.29 · Keune, *Number Fields* -/

@[expose] public section

open IsDedekindDomain

theorem IsDedekindDomain.valuation_eq_of_extended_prime
    {R K : Type*} [CommRing R] [IsDedekindDomain R] [Field K]
    [Algebra R K] [IsFractionRing R K]
    (P : Set (HeightOneSpectrum R))
    [IsDedekindDomain (Set.integer Pᶜ K)] [IsFractionRing (Set.integer Pᶜ K) K]
    (p : HeightOneSpectrum R) (hp : p ∈ P)
    (q : HeightOneSpectrum (Set.integer Pᶜ K))
    (hq : q.asIdeal = p.asIdeal.map (algebraMap R (Set.integer Pᶜ K)))
    (x : Kˣ) :
    q.valuation K (x : K) = p.valuation K (x : K) := by
  let B := Set.integer Pᶜ K
  let f := algebraMap R B
  let g := algebraMap B K
  have hgf (a : R) : g (f a) = algebraMap R K a := by
    rfl
  have hB (z : B) : p.valuation K (g z) ≤ 1 := by
    exact z.property p (by simp [hp])
  have hP (a : R) (n : ℕ) :
      p.valuation K (algebraMap R K a) ≤ WithZero.exp (-(n : ℤ)) ↔
        a ∈ p.asIdeal ^ n := by
    rw [p.valuation_of_algebraMap, p.intValuation_le_pow_iff_mem]
  have hQ (a : B) (n : ℕ) :
      q.valuation K (g a) ≤ WithZero.exp (-(n : ℤ)) ↔
        a ∈ q.asIdeal ^ n := by
    unfold g
    rw [q.valuation_of_algebraMap, q.intValuation_le_pow_iff_mem]
  have he (n : ℕ) : q.asIdeal ^ n = (p.asIdeal ^ n).map f := by
    rw [Ideal.map_pow, hq]
  have hc (a : R) (n : ℕ) :
      q.valuation K (algebraMap R K a) ≤ WithZero.exp (-(n : ℤ)) ↔
        p.valuation K (algebraMap R K a) ≤ WithZero.exp (-(n : ℤ)) := by
    rw [← hgf a, hQ (f a) n, hgf a, he n]
    constructor
    · intro ha
      let J : Ideal B :=
        { carrier := {z | p.valuation K (g z) ≤ WithZero.exp (-(n : ℤ))}
          zero_mem' := by
            change p.valuation K (g 0) ≤ WithZero.exp (-(n : ℤ))
            simpa only [map_zero] using (hP 0 n).2 (zero_mem _)
          add_mem' := by
            intro u v hu hv
            change p.valuation K (g (u + v)) ≤ WithZero.exp (-(n : ℤ))
            rw [map_add]
            exact ((p.valuation K).map_add _ _).trans (max_le hu hv)
          smul_mem' := by
            intro u v hv
            change p.valuation K (g v) ≤ WithZero.exp (-(n : ℤ)) at hv
            change p.valuation K (g (u * v)) ≤ WithZero.exp (-(n : ℤ))
            rw [map_mul, map_mul]
            exact (mul_le_of_le_one_left' (hB u)).trans hv }
      have hcomap : p.asIdeal ^ n ≤ Ideal.comap f J := by
        intro r hr
        change p.valuation K (g (f r)) ≤ WithZero.exp (-(n : ℤ))
        rw [hgf]
        exact (hP r n).2 hr
      have hmap : (p.asIdeal ^ n).map f ≤ J :=
        Ideal.map_le_iff_le_comap.mpr hcomap
      have hm := hmap ha
      change p.valuation K (g (f a)) ≤ WithZero.exp (-(n : ℤ)) at hm
      rwa [hgf] at hm
    · intro ha
      exact Ideal.mem_map_of_mem f ((hP a n).1 ha)
  have hpow (z : WithZero (Multiplicative ℤ)) (hz : z ≠ 0) (hz1 : z ≤ 1) :
      ∃ n : ℕ, z = WithZero.exp (-(n : ℤ)) := by
    obtain ⟨i, hi⟩ : ∃ i : ℤ, z = WithZero.exp i := by
      exact ⟨_, (WithZero.exp_log hz).symm⟩
    rw [hi] at hz1 ⊢
    have hi0 : i ≤ 0 := by
      change WithZero.exp i ≤ WithZero.exp (0 : ℤ) at hz1
      exact WithZero.exp_le_exp.mp hz1
    refine ⟨(-i).toNat, ?_⟩
    rw [Int.toNat_of_nonneg (neg_nonneg.mpr hi0), neg_neg]
  have hne (a : R) (ha : a ≠ 0) : algebraMap R K a ≠ 0 := by
    intro h
    exact ha ((IsFractionRing.injective R K) (h.trans (map_zero _).symm))
  have himg (a : R) :
      q.valuation K (algebraMap R K a) = p.valuation K (algebraMap R K a) := by
    by_cases ha : a = 0
    · simp [ha]
    have hu := isUnit_iff_ne_zero.mpr (hne a ha)
    have hp0 := (hP a 0).2 (by simp)
    have hq0 := (hc a 0).2 hp0
    have hp1 : p.valuation K (algebraMap R K a) ≤ 1 := by simpa using hp0
    have hq1 : q.valuation K (algebraMap R K a) ≤ 1 := by simpa using hq0
    obtain ⟨m, hm⟩ := hpow _ (hu.map (p.valuation K)).ne_zero hp1
    obtain ⟨n, hn⟩ := hpow _ (hu.map (q.valuation K)).ne_zero hq1
    apply le_antisymm
    · rw [hm]
      exact (hc a m).2 hm.le
    · rw [hn]
      exact (hc a n).1 hn.le
  obtain ⟨⟨a, b⟩, hab⟩ := IsLocalization.surj (nonZeroDivisors R) (x : K)
  change (x : K) * algebraMap R K (b : R) = algebraMap R K a at hab
  have hb : algebraMap R K (b : R) ≠ 0 := by
    apply hne
    exact nonZeroDivisors.ne_zero b.property
  rw [(eq_div_iff hb).mpr hab, map_div₀, map_div₀, himg, himg]
