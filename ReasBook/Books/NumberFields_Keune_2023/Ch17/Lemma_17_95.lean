/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch16.Exercise_16_100_Ramification
public import NumberFields_Keune_2023.Ch16.Theorem_16_25_Frobenius
public import NumberFields_Keune_2023.Ch17.Lemma_17_95_TraceIdeal
public import NumberFields_Keune_2023.Ch17.Remark_17_97_Different
public import Mathlib.FieldTheory.Galois.Abelian
public import Mathlib.NumberTheory.LocalField.Basic
public import NumberFields_Keune_2023.Ch17.Proposition_17_94
public import Mathlib.NumberTheory.RamificationInertia.Galois
public import Mathlib.RingTheory.Flat.TorsionFree
public import Mathlib.FieldTheory.Galois.IsGaloisGroup
public import Mathlib.RingTheory.DedekindDomain.Different
public import Mathlib.RingTheory.Localization.NormTrace
public import Mathlib.RingTheory.FractionalIdeal.Inverse
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

/-! # Lemma 17.41 · Keune, *Number Fields* -/

@[expose] public section

noncomputable section

open scoped NumberField nonZeroDivisors Pointwise
open IsLocalRing

namespace NumberField.Ramification

private theorem localIntegerFinite
    (F E : Type*) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [Field E] [ValuativeRel E] [TopologicalSpace E]
    [IsNonarchimedeanLocalField E] [Algebra F E]
    [(ValuativeRel.valuation F).HasExtension (ValuativeRel.valuation E)] :
    Module.Finite (ValuativeRel.valuation F).valuationSubring (ValuativeRel.valuation E).valuationSubring := by
  let R := (ValuativeRel.valuation F).valuationSubring
  let S := (ValuativeRel.valuation E).valuationSubring
  letI : UniformSpace F := IsTopologicalAddGroup.rightUniformSpace F
  letI : IsUniformAddGroup F := isUniformAddGroup_of_addCommGroup (G := F)
  haveI : IsPrecomplete (maximalIdeal R) R := by
    change IsPrecomplete (maximalIdeal ↥(ValuativeRel.valuation F).integer) ↥(ValuativeRel.valuation F).integer
    infer_instance
  haveI : IsDiscreteValuationRing R := by
    change IsDiscreteValuationRing ↥(ValuativeRel.valuation F).integer
    infer_instance
  haveI : IsDiscreteValuationRing S := by
    change IsDiscreteValuationRing ↥(ValuativeRel.valuation E).integer
    infer_instance
  haveI : Finite (ResidueField S) := by
    change Finite (ResidueField ↥(ValuativeRel.valuation E).integer)
    infer_instance
  haveI : Module.IsTorsionFree R S :=
    Module.isTorsionFree_iff_algebraMap_injective.mpr (by
      intro a b h
      apply Subtype.ext
      apply (algebraMap F E).injective
      exact congrArg (fun x : S => (x : E)) h)
  exact finite_of_precompleteDVR_of_finite_residueField R S Module.Finite.of_finite

theorem prime_local_ramification_index
    (F E : Type*) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [Field E] [ValuativeRel E] [TopologicalSpace E]
    [IsNonarchimedeanLocalField E] [Algebra F E] [FiniteDimensional F E]
    [IsGalois F E] [Fact (Nat.card Gal(E/F)).Prime]
    [(ValuativeRel.valuation F).HasExtension (ValuativeRel.valuation E)]
    (hram : ¬ LocalField.IsUnramified F E) :
    (maximalIdeal (ValuativeRel.valuation F).valuationSubring).ramificationIdx'
      (maximalIdeal (ValuativeRel.valuation E).valuationSubring) = Nat.card Gal(E/F) := by
  classical
  let R := (ValuativeRel.valuation F).valuationSubring
  let S := (ValuativeRel.valuation E).valuationSubring
  let p := maximalIdeal R
  let q := maximalIdeal S
  let D := S.decompositionSubgroup F
  have hI : LocalField.inertiaSubgroup F E = ⊤ :=
    (Subgroup.eq_bot_or_eq_top_of_prime_card _).resolve_left hram
  have hsub : LocalField.inertiaSubgroup F E ≤ D := by
    rintro g ⟨g',_,rfl⟩
    exact g'.property
  have hD : D = ⊤ := top_unique (hI ▸ hsub)
  let e : D ≃* Gal(E/F) := MulEquiv.ofBijective D.subtype
    ⟨Subtype.val_injective, fun g => ⟨⟨g, by rw [hD]; trivial⟩,rfl⟩⟩
  haveI : IsGaloisGroup D F E := IsGaloisGroup.of_mulEquiv e (fun _ _ => rfl)
  haveI : Module.Finite R S := localIntegerFinite F E
  haveI : IsDiscreteValuationRing R := by
    change IsDiscreteValuationRing ↥(ValuativeRel.valuation F).integer
    infer_instance
  haveI : IsDiscreteValuationRing S := by
    change IsDiscreteValuationRing ↥(ValuativeRel.valuation E).integer
    infer_instance
  haveI : Module.IsTorsionFree R S := by
    apply Module.isTorsionFree_iff_algebraMap_injective.mpr
    intro a b h
    apply Subtype.ext
    apply (algebraMap F E).injective
    exact congrArg (fun x : S => (x : E)) h
  haveI : SMulDistribClass D S E :=
    ⟨by intro g x y; exact (g : Gal(E/F)).map_mul (x : E) y⟩
  haveI : IsGaloisGroup D R S := IsGaloisGroup.of_isFractionRing D R S F E
  haveI : Finite (R ⧸ p) := by
    change Finite (ResidueField ↥(ValuativeRel.valuation F).integer)
    infer_instance
  haveI : p.IsPrime := inferInstanceAs ((maximalIdeal R).IsPrime)
  haveI : q.IsPrime := inferInstanceAs ((maximalIdeal S).IsPrime)
  haveI : q.LiesOver p := inferInstanceAs ((maximalIdeal S).LiesOver (maximalIdeal R))
  have hall : q.inertia D = ⊤ := by
    apply top_unique
    intro g _
    have hg : (g : Gal(E/F)) ∈ LocalField.inertiaSubgroup F E := by rw [hI]; trivial
    obtain ⟨g',hg',heq⟩ := hg
    have hgg : g' = g := Subtype.ext heq
    subst g'
    have hegr : MulSemiringAction.toRingAut D (ResidueField S) g = 1 := hg'
    intro x
    have hh := congrArg (fun f : ResidueField S ≃+* ResidueField S => f (residue S x)) hegr
    have hres : residue S (g • x) = residue S x := by
      rw [IsLocalRing.ResidueField.residue_smul]
      exact hh
    change g • x - x ∈ q
    exact Ideal.Quotient.eq_zero_iff_mem.mp (by
      change residue S (g • x - x) = 0
      rw [map_sub,hres,sub_self])
  have hcard := Ideal.card_inertia_eq_ramificationIdxIn (G := D) p q
  rw [hall, Subgroup.card_top, Ideal.ramificationIdxIn_eq_ramificationIdx p q D] at hcard
  rw [Ideal.ramificationIdx'_eq_ramificationIdx p q (IsDiscreteValuationRing.not_a_field R)]
  exact hcard.symm.trans (Nat.card_congr e.toEquiv)

end NumberField.Ramification
open scoped nonZeroDivisors
open FractionalIdeal

namespace DVRTrace

theorem trace_dual_membership
    {A B K L : Type*} [CommRing A] [IsDomain A] [IsIntegrallyClosed A]
    [CommRing B] [IsDomain B] [IsDedekindDomain B] [Algebra A B]
    [Field K] [Field L] [Algebra A K] [Algebra K L] [Algebra B L] [Algebra A L]
    [IsScalarTower A K L] [IsScalarTower A B L]
    [IsFractionRing A K] [IsFractionRing B L] [Module.IsTorsionFree A B]
    [FiniteDimensional K L] [Algebra.IsSeparable K L] [IsIntegralClosure B A L]
    (z : L) :
    (∀ y : B, Algebra.trace K L (z * algebraMap B L y) ∈ Set.range (algebraMap A K)) ↔
    (∀ b ∈ differentIdeal A B, z * algebraMap B L b ∈ Set.range (algebraMap B L)) := by
  let D : FractionalIdeal B⁰ L := differentIdeal A B
  have hD : D = (FractionalIdeal.dual A K (1 : FractionalIdeal B⁰ L))⁻¹ :=
    coeIdeal_differentIdeal A K L B
  have hDn : D ≠ 0 := by rw [hD]; simp
  have he : FractionalIdeal.dual A K (1 : FractionalIdeal B⁰ L) = D⁻¹ := by rw [hD, inv_inv]
  calc
    (∀ y : B, Algebra.trace K L (z * algebraMap B L y) ∈ Set.range (algebraMap A K)) ↔
      z ∈ FractionalIdeal.dual A K (1 : FractionalIdeal B⁰ L) := by
      rw [FractionalIdeal.mem_dual (by simp : (1 : FractionalIdeal B⁰ L) ≠ 0)]
      simp only [Algebra.traceForm_apply, FractionalIdeal.mem_one_iff]
      constructor
      · rintro h b ⟨a,rfl⟩
        exact h a
      · intro h b
        exact h _ ⟨b,rfl⟩
    _ ↔ z ∈ D⁻¹ := by rw [he]
    _ ↔ (∀ b ∈ differentIdeal A B, z * algebraMap B L b ∈ Set.range (algebraMap B L)) := by
      rw [FractionalIdeal.mem_inv_iff hDn]
      simp only [D, FractionalIdeal.mem_coeIdeal, FractionalIdeal.mem_one_iff]
      constructor
      · intro h b hb
        exact h _ ⟨b,hb,rfl⟩
      · rintro h b ⟨a,ha,rfl⟩
        exact h a ha

end DVRTrace

open scoped nonZeroDivisors
open IsLocalRing

namespace DVRTrace

theorem div_mem_range_iff_span
    {R F : Type*} [CommRing R] [Field F]
    (f : R →+* F) (hf : Function.Injective f)
    (x a : R) (ha : a ≠ 0) :
    f x / f a ∈ Set.range f ↔
      x ∈ Ideal.span ({a} : Set R) := by
  have hfa : f a ≠ 0 := by
    intro h
    apply ha
    apply hf
    simpa using h
  rw [Ideal.mem_span_singleton]
  constructor
  · rintro ⟨b, hb⟩
    refine ⟨b, ?_⟩
    apply hf
    rw [map_mul]
    have h := (eq_div_iff hfa).mp hb
    exact h.symm.trans (mul_comm _ _)
  · rintro ⟨b, rfl⟩
    refine ⟨b, ?_⟩
    rw [eq_div_iff hfa, map_mul, mul_comm]

theorem traceSpan_le_principal_iff
    {A B K L : Type*}
    [CommRing A] [IsDomain A]
    [CommRing B] [IsDomain B]
    [Field K] [Field L]
    [Algebra A B] [Algebra A K]
    [Algebra A L] [Algebra B L] [Algebra K L]
    [IsScalarTower A B L] [IsScalarTower A K L]
    [IsFractionRing A K] [IsFractionRing B L]
    [Module.Finite A B] [Module.Free A B]
    [FiniteDimensional K L]
    (I D : Ideal B)
    (traceInt : B → A)
    (a : A) (ha : a ≠ 0)
    (hab : Function.Injective (algebraMap A B))
    (hcompat : ∀ x : B,
      algebraMap A K (traceInt x) =
        Algebra.trace K L (algebraMap B L x))
    (hdual : ∀ z : L,
      (∀ y : B,
        Algebra.trace K L (z * algebraMap B L y) ∈
          Set.range (algebraMap A K)) ↔
      (∀ b ∈ D,
        z * algebraMap B L b ∈ Set.range (algebraMap B L))) :
    Ideal.span (traceInt '' (I : Set B)) ≤
        Ideal.span ({a} : Set A) ↔
      I * D ≤ Ideal.map (algebraMap A B)
        (Ideal.span ({a} : Set A)) := by
  have hAK := IsFractionRing.injective A K
  have hBL := IsFractionRing.injective B L
  have haB : algebraMap A B a ≠ 0 := by
    intro h
    apply ha
    apply hab
    simpa using h
  let z : B → L := fun x =>
    (algebraMap A K a)⁻¹ • algebraMap B L x
  have htrace (x y : B) :
      Algebra.trace K L (z x * algebraMap B L y) =
        algebraMap A K (traceInt (x * y)) /
          algebraMap A K a := by
    dsimp [z]
    rw [smul_mul_assoc, ← map_mul, map_smul,
      ← hcompat, smul_eq_mul, div_eq_inv_mul]
  have hmul (x b : B) :
      z x * algebraMap B L b =
        algebraMap B L (x * b) /
          algebraMap B L (algebraMap A B a) := by
    dsimp [z]
    rw [smul_mul_assoc, ← map_mul, Algebra.smul_def,
      map_inv₀, div_eq_inv_mul]
    rw [← IsScalarTower.algebraMap_apply A K L,
      ← IsScalarTower.algebraMap_apply A B L]
  have hpoint (x : B) :
      (∀ y : B, traceInt (x * y) ∈
        Ideal.span ({a} : Set A)) ↔
      (∀ b ∈ D, x * b ∈
        Ideal.span ({algebraMap A B a} : Set B)) := by
    constructor
    · intro h b hb
      have hleft : ∀ y : B, Algebra.trace K L (z x * algebraMap B L y) ∈
          Set.range (algebraMap A K) := by
        intro y
        rw [htrace]
        exact (div_mem_range_iff_span (algebraMap A K) hAK _ a ha).mpr (h y)
      have hright := (hdual (z x)).mp hleft b hb
      rw [hmul] at hright
      exact (div_mem_range_iff_span (algebraMap B L) hBL _ (algebraMap A B a) haB).mp hright
    · intro h y
      have hright : ∀ b ∈ D, z x * algebraMap B L b ∈ Set.range (algebraMap B L) := by
        intro b hb
        rw [hmul]
        exact (div_mem_range_iff_span (algebraMap B L) hBL _ (algebraMap A B a) haB).mpr (h b hb)
      have hleft := (hdual (z x)).mpr hright y
      rw [htrace] at hleft
      exact (div_mem_range_iff_span (algebraMap A K) hAK _ a ha).mp hleft
  rw [Ideal.map_span, Set.image_singleton,
    Ideal.span_le, Ideal.mul_le]
  constructor
  · intro h x hx b hb
    apply (hpoint x).mp _ b hb
    intro y
    apply h
    exact ⟨x * y, I.mul_mem_right y hx, rfl⟩
  · intro h t ht
    rcases ht with ⟨x, hx, rfl⟩
    have hxy := (hpoint x).mpr (fun b hb => h x hx b hb)
    simpa using hxy 1

theorem trace_exponent_cut
    {A B : Type*}
    [CommRing A] [CommRing B] [Algebra A B]
    (p T : Ideal A) (q D : Ideal B)
    (e d s : ℕ) (he : 0 < e)
    (hmap : Ideal.map (algebraMap A B) p = q ^ e)
    (hd : D = q ^ d)
    (hq : StrictAnti (fun n : ℕ => q ^ n))
    (hcontain : ∀ k : ℕ,
      T ≤ p ^ k ↔
        q ^ s * D ≤ Ideal.map (algebraMap A B) (p ^ k)) :
    ∀ k : ℕ, T ≤ p ^ k ↔ k ≤ (d + s) / e := by
  intro k
  rw [hcontain k, hd, ← pow_add, Ideal.map_pow,
    hmap, ← pow_mul]
  change q ^ (s + d) ≤ q ^ (e * k) ↔ _
  rw [hq.le_iff_ge, Nat.le_div_iff_mul_le he]
  rw [Nat.add_comm s d, Nat.mul_comm e k]

theorem ideal_ne_bot_of_exponent_cut
    {R : Type*} [CommRing R]
    (T p : Ideal R) (n : ℕ)
    (hcut : ∀ k : ℕ, T ≤ p ^ k ↔ k ≤ n) :
    T ≠ ⊥ := by
  intro hT
  have h : T ≤ p ^ (n + 1) := by
    rw [hT]
    exact bot_le
  have h' : n + 1 ≤ n := (hcut (n + 1)).mp h
  omega

theorem ideal_eq_pow_of_exponent_cut
    {R : Type*} [CommRing R]
    (T p : Ideal R) (n : ℕ)
    (hp : StrictAnti (fun k : ℕ => p ^ k))
    (hclass : T ≠ ⊥ → ∃ m : ℕ, T = p ^ m)
    (hcut : ∀ k : ℕ, T ≤ p ^ k ↔ k ≤ n) :
    T = p ^ n := by
  have hT := ideal_ne_bot_of_exponent_cut T p n hcut
  obtain ⟨m, hm⟩ := hclass hT
  have hmn : m ≤ n := (hcut m).mp (le_of_eq hm)
  have hnm : n ≤ m := by
    have h := (hcut n).mpr le_rfl
    rw [hm] at h
    exact hp.le_iff_ge.mp h
  rw [hm, Nat.le_antisymm hmn hnm]

theorem trace_ideal_from_containment
    {A B : Type*}
    [CommRing A] [CommRing B] [Algebra A B]
    (p T : Ideal A) (q D : Ideal B)
    (e d s : ℕ) (he : 0 < e)
    (hmap : Ideal.map (algebraMap A B) p = q ^ e)
    (hd : D = q ^ d)
    (hp : StrictAnti (fun n : ℕ => p ^ n))
    (hq : StrictAnti (fun n : ℕ => q ^ n))
    (hclass : T ≠ ⊥ → ∃ m : ℕ, T = p ^ m)
    (hcontain : ∀ k : ℕ,
      T ≤ p ^ k ↔
        q ^ s * D ≤ Ideal.map (algebraMap A B) (p ^ k)) :
    T = p ^ ((d + s) / e) := by
  apply ideal_eq_pow_of_exponent_cut T p _ hp hclass
  exact trace_exponent_cut p T q D e d s he hmap hd hq hcontain

end DVRTrace

universe u

namespace NumberField

namespace Ramification

section TraceValuation

variable (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
variable (E : Type u) [Field E] [ValuativeRel E] [TopologicalSpace E]
  [IsNonarchimedeanLocalField E]
variable [Algebra F E] [FiniteDimensional F E]
variable [IsGalois F E] [Finite Gal(E/F)] [IsCyclic Gal(E/F)] [Fact (Nat.card Gal(E/F)).Prime]
variable [(ValuativeRel.valuation F).HasExtension (ValuativeRel.valuation E)]
variable [IsDedekindDomain (ValuativeRel.valuation F).valuationSubring]
variable [IsDedekindDomain (ValuativeRel.valuation E).valuationSubring]

set_option maxRecDepth 1800 in

theorem traceValuation_eq_floor
    (hram : ¬ LocalField.IsUnramified F E) (s : ℕ) (hs : 0 < s) :
    traceValuation F E s =
      (differentExponent F E + s) / Nat.card Gal(E/F) := by
  classical
  let R := (ValuativeRel.valuation F).valuationSubring
  let S := (ValuativeRel.valuation E).valuationSubring
  let p := maximalIdeal R
  let q := maximalIdeal S
  let e := Nat.card Gal(E/F)
  let d := differentExponent F E
  let D := differentIdeal R S
  haveI : Module.Finite R S := localIntegerFinite F E
  haveI : IsDiscreteValuationRing R := by
    change IsDiscreteValuationRing ↥(ValuativeRel.valuation F).integer
    infer_instance
  haveI : IsDiscreteValuationRing S := by
    change IsDiscreteValuationRing ↥(ValuativeRel.valuation E).integer
    infer_instance
  haveI : Module.IsTorsionFree R S :=
    Module.isTorsionFree_iff_algebraMap_injective.mpr (by
      intro a b h
      apply Subtype.ext
      apply (algebraMap F E).injective
      exact congrArg (fun x : S => (x : E)) h)
  haveI : Module.Free R S := Module.free_of_finite_type_torsion_free'
  have integral (x : S) : IsIntegral R (x : E) :=
    (Algebra.IsIntegral.isIntegral x).algebraMap
  haveI : IsIntegralClosure S R E := by
    constructor
    · exact Subtype.val_injective
    · intro x
      constructor
      · intro hx
        exact ⟨⟨x,(Valuation.integer.integers (ValuativeRel.valuation E)).mem_of_integral
          (hx.tower_top (A := S))⟩,rfl⟩
      · rintro ⟨x,rfl⟩
        exact integral x
  have hp0 : p ≠ ⊥ := IsDiscreteValuationRing.not_a_field R
  have hq0 : q ≠ ⊥ := IsDiscreteValuationRing.not_a_field S
  haveI : p.IsPrime := inferInstanceAs ((maximalIdeal R).IsPrime)
  haveI : q.IsPrime := inferInstanceAs ((maximalIdeal S).IsPrime)
  haveI : q.LiesOver p := inferInstanceAs ((maximalIdeal S).LiesOver (maximalIdeal R))
  have he0 : 0 < e := (Fact.out : Nat.Prime (Nat.card Gal(E/F))).pos
  obtain ⟨a,ha⟩ := IsDiscreteValuationRing.exists_irreducible R
  obtain ⟨b,hb⟩ := IsDiscreteValuationRing.exists_irreducible S
  have ha' : p = Ideal.span {a} := ha.maximalIdeal_eq
  have hb' : q = Ideal.span {b} := hb.maximalIdeal_eq
  have hpAnti : StrictAnti (fun n : ℕ => p ^ n) :=
    strictAnti_nat_of_succ_lt fun n => Ideal.pow_succ_lt_pow hp0 n
  have hqAnti : StrictAnti (fun n : ℕ => q ^ n) :=
    strictAnti_nat_of_succ_lt fun n => Ideal.pow_succ_lt_pow hq0 n
  obtain ⟨n,hn⟩ := IsDiscreteValuationRing.ideal_eq_span_pow_irreducible
    (Ideal.map_ne_bot_of_ne_bot hp0) hb
  have hmap0 : Ideal.map (algebraMap R S) p = q ^ n := by
    rw [hn, ← Ideal.span_singleton_pow, ← hb']
  have hen : p.ramificationIdx' q = n := by
    apply Ideal.ramificationIdx'_spec hmap0.le
    rw [hmap0]
    exact (hqAnti (Nat.lt_succ_self n)).not_ge
  have hmap : Ideal.map (algebraMap R S) p = q ^ e := by
    rw [hmap0, ← hen, prime_local_ramification_index F E hram]
  have hDfrac : (D : FractionalIdeal S⁰ E) ≠ 0 := by
    rw [show D = differentIdeal R S from rfl, coeIdeal_differentIdeal R F E S]
    simp
  have hD0 : D ≠ ⊥ := by
    intro hd
    apply hDfrac
    rw [hd, FractionalIdeal.coeIdeal_bot]
  obtain ⟨m,hm⟩ := IsDiscreteValuationRing.ideal_eq_span_pow_irreducible hD0 hb
  have hDpow : D = q ^ m := by
    rw [hm, ← Ideal.span_singleton_pow, ← hb']
  have hcount {A : Type u} [CommRing A] [IsDedekindDomain A]
      (P : Ideal A) [P.IsPrime] (hP0 : P ≠ ⊥) (k : ℕ) :
      (Associates.mk P).count (Associates.mk (P ^ k)).factors = k := by
    have hi := (Ideal.prime_of_isPrime hP0 inferInstance).irreducible
    rw [Ideal.count_associates_factors_eq (pow_ne_zero _ hP0) inferInstance hP0,
      hi.normalizedFactors_pow, normalize_eq, Multiset.count_replicate_self]
  have hd : d = m := by
    change (Associates.mk q).count (Associates.mk D).factors = m
    rw [hDpow]
    exact hcount q hq0 m
  have hDpow' : D = q ^ d := by rw [hDpow,hd]
  have traceIntegral (x : S) : IsIntegral R (Algebra.trace F E (x : E)) :=
    Algebra.isIntegral_trace (integral x)
  let traceInt (x : S) : R := ⟨Algebra.trace F E (x : E),
    (Valuation.integer.integers (ValuativeRel.valuation F)).mem_of_integral (traceIntegral x)⟩
  have hT : traceIdeal F E s = Ideal.span (traceInt '' ((q ^ s : Ideal S) : Set S)) := by
    unfold traceIdeal
    congr 1
    ext y
    constructor
    · rintro ⟨x,hx,hxy⟩
      exact ⟨x,hx,Subtype.ext hxy⟩
    · rintro ⟨x,hx,rfl⟩
      exact ⟨x,hx,rfl⟩
  let T := traceIdeal F E s
  have hcontain (k : ℕ) : T ≤ p ^ k ↔ q ^ s * D ≤
      Ideal.map (algebraMap R S) (p ^ k) := by
    change traceIdeal F E s ≤ p ^ k ↔ _
    rw [hT, ha', Ideal.span_singleton_pow]
    exact DVRTrace.traceSpan_le_principal_iff (q ^ s) D traceInt (a ^ k)
      (pow_ne_zero _ ha.ne_zero) (FaithfulSMul.algebraMap_injective R S)
      (fun _ => rfl) (DVRTrace.trace_dual_membership (A := R) (B := S) (K := F) (L := E))
  have hclass (hT0 : T ≠ ⊥) : ∃ m : ℕ, T = p ^ m := by
    obtain ⟨m, hm⟩ := IsDiscreteValuationRing.ideal_eq_span_pow_irreducible hT0 ha
    refine ⟨m, ?_⟩
    rw [hm, ← Ideal.span_singleton_pow, ← ha']
  have hpow := DVRTrace.trace_ideal_from_containment p T q D e d s he0
    hmap hDpow' hpAnti hqAnti hclass hcontain
  change (Associates.mk p).count (Associates.mk T).factors = (d + s) / e
  rw [hpow]
  exact hcount p hp0 _

end TraceValuation

end Ramification

end NumberField
