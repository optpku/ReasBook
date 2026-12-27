/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import Mathlib.RingTheory.Localization.Ideal
public import Mathlib.RingTheory.Ideal.Over
public import Mathlib.Tactic.LinearCombination
public import NumberFields_Keune_2023.Ch6.Corollary_6_42
public import NumberFields_Keune_2023.Ch6.Corollary_6_42_Factorization
public import Mathlib.RingTheory.Localization.Basic
public import Mathlib.RingTheory.Ideal.Operations
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import NumberFields_Keune_2023.Ch6.Exercise_6_67_Localization

/-! # Corollary 6.27 · Keune, *Number Fields* -/

@[expose] public section

noncomputable section

universe u v

namespace IsDedekindDomain

variable {R : Type u} [CommRing R] [IsDedekindDomain R]

private theorem mem_primeComplInter_clean (P : Set (HeightOneSpectrum R)) (r : R) :
    r ∈ primeComplInter P ↔ ∀ p ∈ P, r ∉ p.asIdeal := by
  simp [primeComplInter, Submonoid.mem_iInf, Ideal.primeCompl, SetLike.mem_coe]

omit [IsDedekindDomain R] in
private theorem idealValuation_eq_one_of_not_dvd (p : HeightOneSpectrum R) (a : Ideal R)
    (h : ¬ p.asIdeal ∣ a) : p.idealValuation a = 1 := by
  rw [HeightOneSpectrum.idealValuation, multiplicity_eq_zero.mpr h]
  simp

private theorem loc_valuation_le_one (P : Set (HeightOneSpectrum R)) (K : Type v) [Field K]
    [Algebra R K] [IsFractionRing R K] (x : localizationAt P K) {p : HeightOneSpectrum R}
    (hp : p ∈ P) : p.valuation K (x : K) ≤ 1 := by
  exact Set.integer_valuation_le_one Pᶜ K x (by simpa using hp)

private theorem exists_denominator_avoiding (K : Type v) [Field K]
    [Algebra R K] [IsFractionRing R K] {Q : Set (HeightOneSpectrum R)}
    (hfin : Q.Finite) (hQ : Q.Nonempty) (x : K)
    (hx : ∀ p ∈ Q, p.valuation K x ≤ 1) :
    ∃ d : R, (∀ p ∈ Q, d ∉ p.asIdeal) ∧ ∃ r : R, algebraMap R K d * x = algebraMap R K r := by
  let D : Ideal R :=
    { carrier := {d : R | algebraMap R K d * x ∈ (algebraMap R K).range}
      zero_mem' := by simp
      add_mem' := fun ⟨a, ha⟩ ⟨b, hb⟩ => ⟨a + b, by rw [map_add, map_add, add_mul, ha, hb]⟩
      smul_mem' := fun a d ⟨b, hb⟩ => ⟨a * b, by
        change algebraMap R K (a * b) = algebraMap R K (a * d) * x
        rw [map_mul, map_mul, hb, mul_assoc]⟩ }
  have hnot (p : HeightOneSpectrum R) (hp : p ∈ Q) : ¬ D ≤ p.asIdeal := by
    intro hh
    obtain ⟨r, ⟨d, hd⟩, hrd⟩ := p.exists_primeCompl_mul_eq_of_integer x (hx p hp)
    exact hd (hh (show d ∈ D from ⟨r, by simpa [mul_comm] using hrd.symm⟩))
  obtain ⟨p, hp⟩ := hQ
  have hnot' : ¬ (D : Set R) ⊆ ⋃ q ∈ Q, (q.asIdeal : Set R) :=
    ((D.subset_union_prime_finite hfin (f := fun q => q.asIdeal) p p (fun q _ _ _ => q.isPrime)).not.mpr
      (fun ⟨q, hq, hh⟩ => hnot q hq hh))
  obtain ⟨d, hd, hdu⟩ := Set.not_subset.mp hnot'
  obtain ⟨r, hr⟩ := hd
  exact ⟨d, fun p hp h => hdu (Set.mem_iUnion.mpr ⟨p, Set.mem_iUnion.mpr ⟨hp, h⟩⟩), r, hr.symm⟩

private theorem exists_representative_mod_localization (P : Set (HeightOneSpectrum R)) (K : Type v)
    [Field K] [Algebra R K] [IsFractionRing R K] (a : Ideal R) (ha : a ≠ 0)
    (h : ∀ p : HeightOneSpectrum R, p.asIdeal ∣ a → p ∈ P)
    (x : localizationAt P K) :
    ∃ y : R, x - algebraMap R (localizationAt P K) y ∈
      a.map (algebraMap R (localizationAt P K)) := by
  classical
  let S := localizationAt P K
  let Q : Set (HeightOneSpectrum R) := {p | p.asIdeal ∣ a}
  let I := a.map (algebraMap R S)
  have hnotQ (p : HeightOneSpectrum R) (hp : p ∉ Q) (hpP : p ∈ P) (y : S) :
      p.valuation K (y : K) ≤ p.idealValuation a := by
    rw [idealValuation_eq_one_of_not_dvd p a hp]
    exact loc_valuation_le_one P K y hpP
  by_cases hQ : Q.Nonempty
  swap
  · refine ⟨0, (mem_map_localizationAt_iff P K a ha _).2 ?_⟩
    exact fun p hp => hnotQ p (fun hp' => hQ ⟨p, hp'⟩) hp _
  have hfin : Q.Finite := by
    refine (Ideal.hasFiniteMulSupport ha).subset ?_
    intro p hp
    have hm : 0 < multiplicity p.asIdeal a := by
      exact Nat.pos_of_ne_zero (fun hz => by
        have hpow : (1 : ℕ) ≤ multiplicity p.asIdeal a :=
          (FiniteMultiplicity.of_prime_left p.prime ha).pow_dvd_iff_le_multiplicity.mp
            (by simpa using (show p.asIdeal ∣ a from hp))
        omega)
    simp only [Function.mem_mulSupport, HeightOneSpectrum.maxPowDividing_eq_pow_multiplicity ha _]
    exact fun h1 => (p.prime.not_unit) (isUnit_of_dvd_one (by
      rw [← h1]; exact dvd_pow_self _ hm.ne'))
  obtain ⟨d, hd, r, hr⟩ := exists_denominator_avoiding K hfin hQ (x : K)
    (fun p hp => loc_valuation_le_one P K x (h p hp))
  have hone : Ideal.span ({d} : Set R) ⊔ a = ⊤ := by
    by_contra hh
    obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal _ hh
    have hle' := le_sup_right.trans hle
    have hMne : M ≠ ⊥ := ne_bot_of_le_ne_bot ha hle'
    let p : HeightOneSpectrum R := ⟨M, hM.isPrime, hMne⟩
    exact hd p (Ideal.dvd_iff_le.mpr hle') (le_sup_left.trans hle (Ideal.mem_span_singleton_self d))
  have hm : (1 : R) ∈ Ideal.span ({d} : Set R) ⊔ a := by rw [hone]; trivial
  obtain ⟨c, hc, b, hb, hcb⟩ := Submodule.mem_sup.mp hm
  obtain ⟨e, he⟩ := Ideal.mem_span_singleton.mp hc
  refine ⟨e * r, (mem_map_localizationAt_iff P K a ha _).mpr ?_⟩
  intro p hp
  by_cases hpd : p ∈ Q
  swap
  · exact hnotQ p hpd hp _
  have hvd : p.valuation K (algebraMap R K d) = 1 := by
    rw [p.valuation_of_algebraMap, p.intValuation_eq_one_iff_mem_primeCompl]
    exact hd p hpd
  have hm' : (algebraMap R K d) * ((x : K) - algebraMap R K (e * r)) = algebraMap R K (r * b) := by
    have hcb' := congrArg (algebraMap R K) hcb
    rw [he] at hcb'
    simp only [map_mul, map_add, map_one] at hcb'
    rw [map_mul, map_mul, mul_sub, hr]
    linear_combination -(algebraMap R K r) * hcb'
  have hbound := (mem_map_localizationAt_iff P K a ha (algebraMap R S (r * b))).mp
    (Ideal.mem_map_of_mem _ (Ideal.mul_mem_left _ _ hb)) p hp
  change p.valuation K ((x : K) - algebraMap R K (e * r)) ≤ p.idealValuation a
  change p.valuation K (algebraMap R K (r * b)) ≤ p.idealValuation a at hbound
  simpa only [← hm', map_mul, hvd, one_mul] using hbound

/-- When a proper nonzero ideal has all its prime divisors in `P`, it is disjoint from the
elements avoiding every prime in `P`. -/
theorem disjoint_primeComplInter_of_dvd (P : Set (HeightOneSpectrum R)) (hP : P.Nonempty)
    (𝔞 : Ideal R) (h𝔞 : 𝔞 ≠ 0) (hproper : 𝔞 ≠ ⊤)
    (h : ∀ v : HeightOneSpectrum R, v.asIdeal ∣ 𝔞 → v ∈ P) :
    Disjoint (primeComplInter P : Set R) (𝔞 : Set R) := by
  rw [Set.disjoint_left]
  intro x hx hxa
  obtain ⟨M, hM, hm⟩ := Ideal.exists_le_maximal 𝔞 hproper
  let p : HeightOneSpectrum R := ⟨M, hM.isPrime, ne_bot_of_le_ne_bot h𝔞 hm⟩
  exact ((mem_primeComplInter_clean P x).mp hx) p
    (h p (Ideal.dvd_iff_le.mpr hm)) (hm hxa)

/-- Finite prime avoidance gives an element of the ideal outside all primes in `P` when
no prime divisor of the ideal belongs to `P`. -/
theorem not_disjoint_primeComplInter_of_notMem (P : Set (HeightOneSpectrum R))
    (hfin : P.Finite) (hP : P.Nonempty)
    (𝔞 : Ideal R) (h𝔞 : 𝔞 ≠ 0)
    (h : ∀ v : HeightOneSpectrum R, v.asIdeal ∣ 𝔞 → v ∉ P) :
    ¬ Disjoint (primeComplInter P : Set R) (𝔞 : Set R) := by
  classical
  intro hd
  obtain ⟨p, hp⟩ := hP
  have hsub : (𝔞 : Set R) ⊆ ⋃ q ∈ P, (q.asIdeal : Set R) := by
    intro r hr
    by_contra hn
    have hm : r ∈ primeComplInter P := by
      apply (mem_primeComplInter_clean P r).mpr
      exact fun q hq hrq => hn (Set.mem_iUnion.mpr ⟨q, Set.mem_iUnion.mpr ⟨hq, hrq⟩⟩)
    exact Set.disjoint_left.mp hd hm hr
  obtain ⟨q, hq, hle⟩ := (Ideal.subset_union_prime_finite hfin (f := fun q => q.asIdeal)
    p p (fun q _ _ _ => q.isPrime)).mp hsub
  exact h q (Ideal.dvd_iff_le.mpr hle) hq

theorem comap_map_localizationAt_eq_self_of_dvd (P : Set (HeightOneSpectrum R))
    (K : Type v) [Field K] [Algebra R K] [IsFractionRing R K] (𝔞 : Ideal R) (h𝔞 : 𝔞 ≠ 0)
    (h : ∀ v : HeightOneSpectrum R, v.asIdeal ∣ 𝔞 → v ∈ P) :
    (Ideal.map (algebraMap R (localizationAt P K)) 𝔞).comap (algebraMap R (localizationAt P K)) =
      𝔞 := by
  rw [comap_map_localizationAt_eq_maxPowDividingProd P K 𝔞 h𝔞]
  unfold maxPowDividingProd
  let f (q : HeightOneSpectrum R) := q.maxPowDividing 𝔞
  have hf : Function.HasFiniteMulSupport f := Ideal.hasFiniteMulSupport h𝔞
  have hs : (↑hf.toFinset : Set (HeightOneSpectrum R)) ⊆ P := by
    intro q hq
    apply h q
    by_contra hnot
    have hh : f q = 1 := by
      dsimp [f]
      rw [HeightOneSpectrum.maxPowDividing_eq_pow_multiplicity h𝔞 _,
        multiplicity_eq_zero.mpr hnot, pow_zero]
    exact (hf.mem_toFinset.mp hq) hh
  have hs' : P ∩ Function.mulSupport f ⊆ ↑hf.toFinset :=
    fun q hq => hf.mem_toFinset.mpr hq.2
  rw [finprod_mem_eq_prod_of_subset f hs' hs, ← finprod_eq_prod f hf]
  exact Ideal.finprod_heightOneSpectrum_factorization h𝔞

noncomputable def quotientEquivMapLocalizationAt (P : Set (HeightOneSpectrum R)) (K : Type v)
    [Field K] [Algebra R K] [IsFractionRing R K] (𝔞 : Ideal R) (h𝔞 : 𝔞 ≠ 0)
    (h : ∀ v : HeightOneSpectrum R, v.asIdeal ∣ 𝔞 → v ∈ P) :
    (R ⧸ 𝔞) ≃ₐ[R]
      (localizationAt P K ⧸ Ideal.map (algebraMap R (localizationAt P K)) 𝔞) :=
  AlgEquiv.ofBijective
    (Ideal.Quotient.liftₐ 𝔞
      (Algebra.ofId R
        (localizationAt P K ⧸ Ideal.map (algebraMap R (localizationAt P K)) 𝔞))
      (fun _ hx ↦ Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem _ hx)))
    (by
      let S := localizationAt P K
      let I := 𝔞.map (algebraMap R S)
      let f := Ideal.Quotient.liftₐ 𝔞 (Algebra.ofId R (S ⧸ I))
        (fun _ hx ↦ Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem _ hx))
      change Function.Bijective f
      constructor
      · apply (injective_iff_map_eq_zero f).mpr
        intro z hz
        obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
        change Ideal.Quotient.mk I (algebraMap R S x) = 0 at hz
        rw [Ideal.Quotient.eq_zero_iff_mem] at hz ⊢
        rw [← comap_map_localizationAt_eq_self_of_dvd P K 𝔞 h𝔞 h]
        exact hz
      · intro z
        obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
        obtain ⟨y, hy⟩ := exists_representative_mod_localization P K 𝔞 h𝔞 h x
        refine ⟨Ideal.Quotient.mk 𝔞 y, ?_⟩
        change Ideal.Quotient.mk I (algebraMap R S y) = Ideal.Quotient.mk I x
        symm
        apply eq_of_sub_eq_zero
        rw [← map_sub]
        exact Ideal.Quotient.eq_zero_iff_mem.mpr hy)

@[simp]
theorem quotientEquivMapLocalizationAt_mk (P : Set (HeightOneSpectrum R)) (K : Type v) [Field K]
    [Algebra R K] [IsFractionRing R K] (𝔞 : Ideal R) (h𝔞 : 𝔞 ≠ 0)
    (h : ∀ v : HeightOneSpectrum R, v.asIdeal ∣ 𝔞 → v ∈ P) (x : R) :
    quotientEquivMapLocalizationAt P K 𝔞 h𝔞 h (Ideal.Quotient.mk 𝔞 x) =
      Ideal.Quotient.mk (Ideal.map (algebraMap R (localizationAt P K)) 𝔞)
        (algebraMap R (localizationAt P K) x) := rfl

@[simp]
theorem quotientEquivMapLocalizationAt_symm_apply_mk (P : Set (HeightOneSpectrum R)) (K : Type v)
    [Field K] [Algebra R K] [IsFractionRing R K] (𝔞 : Ideal R) (h𝔞 : 𝔞 ≠ 0)
    (h : ∀ v : HeightOneSpectrum R, v.asIdeal ∣ 𝔞 → v ∈ P) (x : R) :
    (quotientEquivMapLocalizationAt P K 𝔞 h𝔞 h).symm
        (Ideal.Quotient.mk (Ideal.map (algebraMap R (localizationAt P K)) 𝔞)
          (algebraMap R (localizationAt P K) x)) =
      Ideal.Quotient.mk 𝔞 x := by
  rw [← quotientEquivMapLocalizationAt_mk P K 𝔞 h𝔞 h, AlgEquiv.symm_apply_apply]

theorem map_localizationAt_eq_top_of_notMem_of_dvd (P : Set (HeightOneSpectrum R)) (K : Type v)
    [Field K] [Algebra R K] [IsFractionRing R K] (𝔞 : Ideal R) (h𝔞 : 𝔞 ≠ 0)
    (h : ∀ v : HeightOneSpectrum R, v.asIdeal ∣ 𝔞 → v ∉ P) :
    Ideal.map (algebraMap R (localizationAt P K)) 𝔞 = ⊤ := by
  apply (Ideal.eq_top_iff_one _).mpr
  apply (mem_map_localizationAt_iff P K 𝔞 h𝔞 _).mpr
  intro p hp
  have hnd : ¬ p.asIdeal ∣ 𝔞 := fun h' => h p h' hp
  rw [idealValuation_eq_one_of_not_dvd p 𝔞 hnd]
  exact loc_valuation_le_one P K 1 hp

end IsDedekindDomain
