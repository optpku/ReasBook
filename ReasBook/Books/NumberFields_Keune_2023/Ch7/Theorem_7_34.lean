/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch7.Definition_7_30
public import NumberFields_Keune_2023.Ch7.Lemma_7_32
public import NumberFields_Keune_2023.Ch7.Theorem_7_34_TotalRamification
public import Mathlib.RingTheory.DedekindDomain.Basic
public import Mathlib.RingTheory.DedekindDomain.IntegralClosure
public import Mathlib.NumberTheory.RamificationInertia.Valuation
public import Mathlib.NumberTheory.RamificationInertia.Basic
public import Mathlib.FieldTheory.PrimitiveElement
public import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
public import Mathlib.RingTheory.Ideal.Norm.AbsNorm
public import Mathlib.RingTheory.Ideal.Over
public import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.RamificationInertia.Basic
public import Mathlib.FieldTheory.Minpoly.Field
public import Mathlib.FieldTheory.Separable
public import Mathlib.RingTheory.Polynomial.Eisenstein.Distinguished
public import Mathlib.RingTheory.Polynomial.GaussLemma

/-! # Theorem 7.20 · Keune, *Number Fields* -/

@[expose] public section

noncomputable section

namespace Ideal

open IsDedekindDomain Polynomial

universe u v w x

variable {R : Type u} {K : Type v} {L : Type w} {S : Type x}
variable [CommRing R] [IsDedekindDomain R]
variable [Field K] [Algebra R K] [IsFractionRing R K]
variable [Field L] [Algebra K L] [Algebra R L] [IsScalarTower R K L]
variable [FiniteDimensional K L] [Algebra.IsSeparable K L]
variable [CommRing S] [Algebra R S] [Algebra S L] [IsScalarTower R S L]
variable [Algebra.IsAlgebraic R L]
variable [IsIntegralClosure S R L]

private theorem pow_mem_not_mem_succ
    [IsDomain S] [IsDedekindDomain S] {q : _root_.IsDedekindDomain.HeightOneSpectrum S} {θ : S}
    (hθ : q.intValuation θ = WithZero.exp (-1 : ℤ)) (i : ℕ) :
    θ^i ∈ q.asIdeal^i ∧ θ^i ∉ q.asIdeal^(i+1) := by
  rw [← q.intValuation_le_pow_iff_mem, ← q.intValuation_le_pow_iff_mem, map_pow, hθ]
  rw [← WithZero.exp_nsmul, nsmul_eq_mul, mul_neg_one]
  simp only [WithZero.exp_le_exp, Nat.cast_add, Nat.cast_one]
  omega

private theorem term_mem_of_other_terms_mem_zero_sum
    {q : Ideal S} {N i : ℕ} {t : ℕ → S} (hi : i < N)
    (hsum : ∑ j ∈ Finset.range N, t j = 0)
    (hother : ∀ j < N, j ≠ i → t j ∈ q) : t i ∈ q := by
  have hh := Ideal.sum_mem q (fun j hj ↦
    hother j (Finset.mem_range.mp (Finset.mem_of_mem_erase hj)) (Finset.ne_of_mem_erase hj))
  have he := Finset.add_sum_erase (Finset.range N) t (Finset.mem_range.mpr hi)
  rw [hsum, add_eq_zero_iff_eq_neg] at he
  rw [he]
  exact q.neg_mem hh

theorem totallyRamified_iff_exists_isMonicEisensteinAt_minpoly
    (𝔭 : Ideal R) [𝔭.IsMaximal] (hp : 𝔭 ≠ ⊥) :
    TotallyRamified (K := K) (L := L) 𝔭 S ↔
      ∃ ϑ : L, IsIntegral R ϑ ∧ Algebra.adjoin K ({ϑ} : Set L) = ⊤ ∧
        (minpoly R ϑ).IsMonicEisensteinAt 𝔭 := by

  classical
  haveI : IsDomain S := (IsIntegralClosure.algebraMap_injective S R L).isDomain
  haveI : IsDedekindDomain S := IsIntegralClosure.isDedekindDomain R K L S
  haveI : IsFractionRing S L := IsIntegralClosure.isFractionRing_of_finite_extension R K L S
  haveI : Module.Finite R S := IsIntegralClosure.finite R K L S
  haveI : Algebra.IsIntegral R S := IsIntegralClosure.isIntegral_algebra R L
  haveI : FaithfulSMul R L := (faithfulSMul_iff_algebraMap_injective R L).2 <| by
    rw [IsScalarTower.algebraMap_eq R K L]
    exact (algebraMap K L).injective.comp (IsFractionRing.injective R K)
  haveI : FaithfulSMul R S := (faithfulSMul_iff_algebraMap_injective R S).2 <| by
    intro a b hab
    apply FaithfulSMul.algebraMap_injective R L
    simpa only [← IsScalarTower.algebraMap_apply] using congrArg (algebraMap S L) hab
  haveI : Module.IsTorsionFree R S := Module.isTorsionFree_iff_faithfulSMul.mpr inferInstance
  haveI : NoZeroSMulDivisors R S := ⟨fun {r} {x} h ↦ by
    rw [Algebra.smul_def,mul_eq_zero] at h
    exact h.imp_left (fun h ↦ (map_eq_zero_iff _ (FaithfulSMul.algebraMap_injective R S)).mp h)⟩
  let n := Module.finrank K L
  have hn : 0 < n := Module.finrank_pos
  have hdegree (θ : S) (hθ : IsIntegral R θ) :
      (minpoly R θ).natDegree = (minpoly K (algebraMap S L θ)).natDegree := by
    rw [minpoly.isIntegrallyClosed_eq_field_fractions K L hθ,
      (minpoly.monic hθ).natDegree_map]
  have hmap_minpoly (θ : S) :
      minpoly R (algebraMap S L θ) = minpoly R θ :=
    minpoly.algebraMap_eq (IsIntegralClosure.algebraMap_injective S R L) θ
  constructor
  · intro hram
    obtain ⟨q,hqmax,hqover⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := S) 𝔭
    letI := hqmax
    letI := hqover
    have hq0 : q ≠ ⊥ := Ideal.ne_bot_of_liesOver_of_ne_bot hp q
    let w : _root_.IsDedekindDomain.HeightOneSpectrum S := ⟨q,inferInstance,hq0⟩
    obtain ⟨θ,hθval⟩ := w.intValuation_exists_uniformizer
    have hθ : IsIntegral R θ := Algebra.IsIntegral.isIntegral θ
    let f := minpoly R θ
    let d := f.natDegree
    have hfm : f.Monic := minpoly.monic hθ
    have hdle : d ≤ n := by
      change (minpoly R θ).natDegree ≤ _
      rw [hdegree θ hθ]
      exact minpoly.natDegree_le _
    have hmap : 𝔭.map (algebraMap R S) ≤ q^n := by
      have he := hram.spec q ⟨inferInstance,inferInstance⟩
      rw [← Ideal.ramificationIdx'_eq_ramificationIdx 𝔭 q hp] at he
      change 𝔭.ramificationIdx' q = n at he
      rw [← he]
      exact Ideal.le_pow_ramificationIdx'
    have hcoeff (a : R) (ha : a ∈ 𝔭) : algebraMap R S a ∈ q^n :=
      hmap (Ideal.mem_map_of_mem _ ha)
    let T (j : ℕ) := algebraMap R S (f.coeff j) * θ^j
    have hsum : ∑ j ∈ Finset.range (d+1), T j = 0 := by
      change ∑ j ∈ Finset.range (f.natDegree+1), algebraMap R S (f.coeff j)*θ^j = 0
      simpa only [Polynomial.aeval_eq_sum_range,Algebra.smul_def] using minpoly.aeval R θ
    have hex : ∃ i : ℕ, i ≤ d ∧ f.coeff i ∉ 𝔭 := ⟨d,le_rfl,by
      rw [show f.coeff d = 1 from hfm.coeff_natDegree]
      exact Ideal.IsPrime.one_notMem inferInstance⟩
    let i := Nat.find hex
    have hi := Nat.find_spec hex
    have hmi (j : ℕ) (hj : j < i) : f.coeff j ∈ 𝔭 := by
      by_contra hbad
      exact Nat.find_min hex hj ⟨by omega,hbad⟩
    have hni : n ≤ i := by
      by_contra! hlt
      have hrest (j : ℕ) (hj : j < d+1) (hji : j ≠ i) : T j ∈ q^(i+1) := by
        rcases lt_or_gt_of_ne hji with hji | hij
        · exact Ideal.mul_mem_right _ _ ((Ideal.pow_le_pow_right (by omega)) (hcoeff _ (hmi j hji)))
        · exact Ideal.mul_mem_left _ _ ((Ideal.pow_le_pow_right (by omega))
            (pow_mem_not_mem_succ hθval j).1)
      have hb := term_mem_of_other_terms_mem_zero_sum (q := q^(i+1)) (i := i)
        (by omega : i < d+1) hsum hrest
      have hc : algebraMap R S (f.coeff i) ∈ q := by
        apply Ideal.mem_prime_of_mul_mem_pow hq0 (pow_mem_not_mem_succ hθval i).2
        simpa [T,mul_comm] using hb
      have hc' : f.coeff i ∈ 𝔭 := by
        rw [Ideal.over_def q 𝔭]
        exact hc
      exact hi.2 hc'
    have hd : d = n := by omega
    have hall (j : ℕ) (hj : j < d) : f.coeff j ∈ 𝔭 :=
      hmi j (by omega)
    have hlead : T d = θ^n := by
      change algebraMap R S (f.coeff d) * θ^d = θ^n
      rw [show f.coeff d = 1 from hfm.coeff_natDegree]
      simp [hd]
    have hconst : f.coeff 0 ∉ 𝔭^2 := by
      intro hbad
      have hrest (j : ℕ) (hj : j < d+1) (hjd : j ≠ d) : T j ∈ q^(n+1) := by
        by_cases hj0 : j = 0
        · subst j
          have ha := Ideal.mem_map_of_mem (algebraMap R S) hbad
          rw [Ideal.map_pow] at ha
          have hb := (pow_le_pow_left' hmap 2) ha
          rw [← pow_mul] at hb
          simpa [T] using (Ideal.pow_le_pow_right (by omega : n+1 ≤ n*2)) hb
        · have hm := Ideal.mul_mem_mul (hcoeff _ (hall j (by omega)))
            (pow_mem_not_mem_succ hθval j).1
          rw [← pow_add] at hm
          exact (Ideal.pow_le_pow_right (by omega)) hm
      have hh := term_mem_of_other_terms_mem_zero_sum (q := q^(n+1)) (i := d)
        (by omega : d < d+1) hsum hrest
      rw [hlead] at hh
      exact (pow_mem_not_mem_succ hθval n).2 hh
    refine ⟨algebraMap S L θ, (IsIntegralClosure.isIntegral_iff (A := S)).2 ⟨θ,rfl⟩, ?_, ?_⟩
    · apply Algebra.adjoin_eq_top_of_intermediateField (by
        intro x hx
        exact Algebra.IsAlgebraic.isAlgebraic x)
      apply (Field.primitive_element_iff_minpoly_natDegree_eq K _).2
      rw [← hdegree θ hθ]
      exact hd
    · rw [hmap_minpoly]
      exact ⟨⟨⟨fun {j} hj ↦ hall j hj⟩,hfm⟩, hconst⟩
  · rintro ⟨x,hx,hgen,heis⟩
    let θ := IsIntegralClosure.mk' S x hx
    have hθx : algebraMap S L θ = x := IsIntegralClosure.algebraMap_mk' S x hx
    have hθ : IsIntegral R θ := Algebra.IsIntegral.isIntegral θ
    let f := minpoly R θ
    have hf : f.IsMonicEisensteinAt 𝔭 := by
      change (minpoly R θ).IsMonicEisensteinAt 𝔭
      rw [← hmap_minpoly θ,hθx]
      exact heis
    have hdeg : f.natDegree = n := by
      change (minpoly R θ).natDegree = _
      rw [hdegree θ hθ,hθx]
      apply (Field.primitive_element_iff_minpoly_natDegree_eq K _).1
      apply (IntermediateField.adjoin_eq_top_iff).2
      exact hgen
    let T (j : ℕ) := algebraMap R S (f.coeff j) * θ^j
    have hsum : ∑ j ∈ Finset.range (n+1), T j = 0 := by
      rw [← hdeg]
      change ∑ j ∈ Finset.range (f.natDegree+1), algebraMap R S (f.coeff j)*θ^j = 0
      simpa only [Polynomial.aeval_eq_sum_range,Algebra.smul_def] using minpoly.aeval R θ
    have hlead : T n = θ^n := by simp [T,← hdeg,hf.monic.coeff_natDegree]
    apply TotallyRamified.of_spec
    intro q hq
    letI : q.IsPrime := hq.1
    letI : q.LiesOver 𝔭 := hq.2
    have hq0 : q ≠ ⊥ := Ideal.ne_bot_of_liesOver_of_ne_bot hp q
    let w : _root_.IsDedekindDomain.HeightOneSpectrum S := ⟨q,inferInstance,hq0⟩
    let v : _root_.IsDedekindDomain.HeightOneSpectrum R := ⟨𝔭,inferInstance,hp⟩
    let e := 𝔭.ramificationIdx' q
    have hel : e ≤ n := Ideal.ramificationIdx_le_finrank S K L q
    have hez : 0 < e := Nat.pos_of_ne_zero (Ideal.IsDedekindDomain.ramificationIdx'_ne_zero_of_liesOver q hp)
    have hmap : 𝔭.map (algebraMap R S) ≤ q^e := Ideal.le_pow_ramificationIdx'
    have hcoeff (a : R) (ha : a ∈ 𝔭) : algebraMap R S a ∈ q^e :=
      hmap (Ideal.mem_map_of_mem _ ha)
    have hθq : θ ∈ q := by
      apply Ideal.IsPrime.mem_of_pow_mem inferInstance n
      rw [← hlead]
      exact term_mem_of_other_terms_mem_zero_sum (q := q) (i := n)
        (by omega : n < n+1) hsum (fun j hj hne ↦
          Ideal.mul_mem_right _ _ ((Ideal.pow_le_self (by omega)) (hcoeff _
            (hf.mem (by omega : j < f.natDegree)))))
    rw [← Ideal.ramificationIdx'_eq_ramificationIdx 𝔭 q hp]
    apply le_antisymm hel
    by_contra! hlt
    have hconstant : f.coeff 0 ∈ 𝔭 := hf.mem (by omega)
    have hv : v.intValuation (f.coeff 0) = WithZero.exp (-1 : ℤ) := by
      have hne : f.coeff 0 ≠ 0 := fun h ↦ hf.notMem (h ▸ (𝔭^2).zero_mem)
      have h₁ := (v.intValuation_le_pow_iff_mem (f.coeff 0) 1).2 (by simpa using hconstant)
      have h₂ := mt (v.intValuation_le_pow_iff_mem (f.coeff 0) 2).1 hf.notMem
      rw [v.intValuation_if_neg hne] at h₁ h₂ ⊢
      simp only [WithZero.exp_le_exp,WithZero.exp_inj] at *
      omega
    have hw : w.intValuation (algebraMap R S (f.coeff 0)) = WithZero.exp (-(e : ℤ)) := by
      rw [← _root_.IsDedekindDomain.HeightOneSpectrum.intValuation_liesOver v w,hv,← WithZero.exp_nsmul,nsmul_eq_mul,mul_neg_one]
    have hh := term_mem_of_other_terms_mem_zero_sum (q := q^(e+1)) (i := 0)
      (by omega : 0 < n+1) hsum (fun j hj hj0 ↦ by
        by_cases hjn : j = n
        · subst j
          rw [hlead]
          exact (Ideal.pow_le_pow_right (by omega)) (Ideal.pow_mem_pow hθq n)
        · have hm := Ideal.mul_mem_mul (hcoeff (f.coeff j) (hf.mem (by omega : j < f.natDegree)))
            (Ideal.pow_mem_pow hθq j)
          rw [← pow_add] at hm
          exact (Ideal.pow_le_pow_right (by omega : e+1 ≤ e+j)) hm)
    have hh' : algebraMap R S (f.coeff 0) ∈ q^(e+1) := by simpa [T] using hh
    have hval := (w.intValuation_le_pow_iff_mem (algebraMap R S (f.coeff 0)) (e+1)).2 hh'
    rw [hw, WithZero.exp_le_exp] at hval
    omega

theorem totallyRamified_of_adjoin_eq_top_isMonicEisensteinAt_minpoly
    (𝔭 : Ideal R) [𝔭.IsMaximal] (ϑ : L) (hϑ : IsIntegral R ϑ)
    (hgen : Algebra.adjoin K ({ϑ} : Set L) = ⊤)
    (heis : (minpoly R ϑ).IsMonicEisensteinAt 𝔭) :
    TotallyRamified (K := K) (L := L) 𝔭 S :=
  (totallyRamified_iff_exists_isMonicEisensteinAt_minpoly (S := S) 𝔭 (by
    intro hp
    subst 𝔭
    exact heis.notMem (by simpa using heis.mem (minpoly.natDegree_pos hϑ)))).2 ⟨ϑ, hϑ, hgen, heis⟩

theorem totallyRamified_of_isMonicEisensteinAt_minpoly_of_adjoin_eq_top
    (𝔭 : Ideal R) [𝔭.IsMaximal] (ϑ : S)
    (hgen : Algebra.adjoin K ({(algebraMap S L) ϑ} : Set L) = ⊤)
    (heis : (minpoly R ((algebraMap S L) ϑ)).IsMonicEisensteinAt 𝔭) :
    TotallyRamified (K := K) (L := L) 𝔭 S := by
  exact totallyRamified_of_adjoin_eq_top_isMonicEisensteinAt_minpoly 𝔭 _
    ((IsIntegralClosure.isIntegral_iff (A := S)).2 ⟨ϑ,rfl⟩) hgen heis

theorem exists_isMonicEisensteinAt_minpoly_adjoin_eq_top_of_totallyRamified
    (𝔭 : Ideal R) [𝔭.IsMaximal] (hp : 𝔭 ≠ ⊥) (h : TotallyRamified (K := K) (L := L) 𝔭 S) :
    ∃ ϑ : S, Algebra.adjoin K ({(algebraMap S L) ϑ} : Set L) = ⊤ ∧
      (minpoly R ((algebraMap S L) ϑ)).IsMonicEisensteinAt 𝔭 := by
  obtain ⟨x,hx,hgen,heis⟩ := (totallyRamified_iff_exists_isMonicEisensteinAt_minpoly (S := S) 𝔭 hp).1 h
  let ϑ := IsIntegralClosure.mk' S x hx
  have hϑ : algebraMap S L ϑ = x := IsIntegralClosure.algebraMap_mk' S x hx
  exact ⟨ϑ, by rwa [hϑ], by rwa [hϑ]⟩

theorem exists_isMonicEisensteinAt_minpoly_of_totallyRamified
    (𝔭 : Ideal R) [𝔭.IsMaximal] (hp : 𝔭 ≠ ⊥) (h : TotallyRamified (K := K) (L := L) 𝔭 S) :
    ∃ ϑ : L, IsIntegral R ϑ ∧ Algebra.adjoin K ({ϑ} : Set L) = ⊤ ∧
      (minpoly R ϑ).IsMonicEisensteinAt 𝔭 :=
  (totallyRamified_iff_exists_isMonicEisensteinAt_minpoly (S := S) 𝔭 hp).1 h

end Ideal
