/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import Mathlib.Tactic
public import Mathlib.NumberTheory.NumberField.ExistsRamified
public import Mathlib.NumberTheory.RamificationInertia.Unramified
public import Mathlib.NumberTheory.RamificationInertia.Galois
public import Mathlib.FieldTheory.Galois.Abelian
public import Mathlib.RingTheory.Nakayama
public import NumberFields_Keune_2023.Ch9.Lemma_9_2
public import NumberFields_Keune_2023.Ch9.Lemma_9_5_Generator

@[expose] public noncomputable section
open scoped NumberField

open NumberField

namespace NFUnique

set_option maxHeartbeats 1500000 in
open scoped Classical in
theorem exists_nontrivial_ker {G H : Type*} [Group G] [Group H]
    [Finite G] [Finite H] (f : G →* H)
    (h : Nat.card H < Nat.card G) :
    ∃ g : G, g ≠ 1 ∧ f g = 1 := by
  classical
  by_contra! hn
  have hinj : Function.Injective f := by
    intro a b hab
    by_contra hne
    apply hn (a / b) (fun he => hne (div_eq_one.mp he))
    rw [map_div, hab, div_self']
  exact (not_le_of_gt h) (Nat.card_le_card_of_injective f hinj)

set_option maxHeartbeats 1500000 in
open scoped Classical in
theorem jump (L : Type*) [Field L] [NumberField L] [IsGalois ℚ L]
    (p : ℕ) [Fact p.Prime]
    (Q : Ideal (𝓞 L)) [Q.IsMaximal]
    (hc : Nat.card Gal(L/ℚ) = p ^ 2)
    (hn : Ideal.absNorm Q = p)
    (ht : Q.inertia Gal(L/ℚ) = ⊤)
    (hstep : ∀ n : ℕ, 0 < n →
      (Q^n).inertia Gal(L/ℚ) = ⊤ →
      ∃ τ : Gal(L/ℚ), τ ≠ 1 ∧
        τ ∈ (Q^(n+1)).inertia Gal(L/ℚ)) :
    ∃ n : ℕ, 0 < n ∧ (Q^n).inertia Gal(L/ℚ) = ⊤ ∧
      (∃ σ : Gal(L/ℚ), σ ∉ (Q^(n+1)).inertia Gal(L/ℚ)) ∧
      ∃ τ : Gal(L/ℚ), τ ≠ 1 ∧
        τ ∈ (Q^(n+1)).inertia Gal(L/ℚ) := by
  classical
  have hQ : Q ≠ ⊤ :=
    Ideal.IsMaximal.ne_top (inferInstance : Q.IsMaximal)
  have hinter : (⨅ i : ℕ, Q^i) = ⊥ :=
    Q.iInf_pow_eq_bot_of_isDomain hQ
  have hcard : 1 < Nat.card Gal(L/ℚ) := by
    rw [hc]
    have hp : 2 ≤ p := (Fact.out : p.Prime).two_le
    nlinarith
  let P : ℕ → Prop := fun n =>
    ∃ σ : Gal(L/ℚ), σ ∉ (Q^(n+1)).inertia Gal(L/ℚ)
  have hex : ∃ n : ℕ, P n := by
    by_contra hnone
    have hall : ∀ (n : ℕ) (σ : Gal(L/ℚ)),
        σ ∈ (Q^(n+1)).inertia Gal(L/ℚ) := by
      intro n σ
      by_contra hσ
      exact hnone ⟨n, σ, hσ⟩
    have hfix : ∀ (σ : Gal(L/ℚ)) (x : 𝓞 L), σ • x = x := by
      intro σ x
      have hx : σ • x - x ∈ (⨅ i : ℕ, Q^i) := by
        refine Ideal.mem_iInf.mpr ?_
        intro i
        cases i with
        | zero => simp
        | succ n =>
          have hm := hall n σ
          change ∀ y : 𝓞 L, σ • y - y ∈ Q^(n+1) at hm
          exact hm x
      rw [hinter] at hx
      exact sub_eq_zero.mp (show σ • x - x = 0 from hx)
    have hid : ∀ σ : Gal(L/ℚ), σ = 1 := by
      intro σ
      have hfix' : ∀ a : 𝓞 L,
          σ (algebraMap (𝓞 L) L a) = algebraMap (𝓞 L) L a := by
        intro a
        exact congrArg (fun z : 𝓞 L => (z : L)) (hfix σ a)
      apply AlgEquiv.ext
      intro x
      change σ x = x
      obtain ⟨a, b, _, rfl⟩ := IsFractionRing.div_surjective (𝓞 L) x
      rw [map_div₀, hfix' a, hfix' b]
    have hinj : Function.Injective (fun _ : Gal(L/ℚ) => ()) := by
      intro σ τ _
      exact (hid σ).trans (hid τ).symm
    have hle : Nat.card Gal(L/ℚ) ≤ Nat.card Unit :=
      Nat.card_le_card_of_injective _ hinj
    have hone : Nat.card Gal(L/ℚ) ≤ 1 := by
      simpa using hle
    exact (not_le_of_gt hcard) hone
  let n : ℕ := Nat.find hex
  have hfail : P n := Nat.find_spec hex
  have hmin : ∀ m : ℕ, m < n → ¬ P m := by
    intro m hm
    exact Nat.find_min hex hm
  have hnpos : 0 < n := by
    apply Nat.pos_of_ne_zero
    intro he
    have hzero : P 0 := he ▸ hfail
    obtain ⟨σ, hσ⟩ := hzero
    apply hσ
    rw [show 0 + 1 = (1 : ℕ) by rfl, pow_one, ht]
    exact Subgroup.mem_top σ
  have htop : (Q^n).inertia Gal(L/ℚ) = ⊤ := by
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hnpos.ne'
    have hlt : m < n := by omega
    have hprev : ¬ P m := hmin m hlt
    apply top_unique
    intro σ _
    rw [hm]
    by_contra hσ
    exact hprev ⟨σ, hσ⟩
  exact ⟨n, hnpos, htop, hfail, hstep n hnpos htop⟩

end NFUnique

namespace NFUnique

set_option maxHeartbeats 1500000 in
lemma prod_contra {R : Type*} [CommRing R] [IsDedekindDomain R]
    (v : IsDedekindDomain.HeightOneSpectrum R) {ι κ : Type*}
    (A : Finset ι) (B : Finset κ) (f : ι → R) (g : κ → R)
    (n p : ℕ) (hp : 0 < p) (hc : A.card = B.card) (ha : 0 < A.card)
    (hf : ∀ i ∈ A, f i ∉ v.asIdeal ^ (n + 1))
    (hg : ∀ j ∈ B, g j ∈ v.asIdeal ^ (n + 1))
    (r : R) (hr : r ∉ v.asIdeal)
    (hd : (∏ j ∈ B, g j) ^ p ∣ (r * ∏ i ∈ A, f i) ^ p) : False := by
  let c := WithZero.exp (-((n + 1 : ℕ) : ℤ))
  have hcpos : 0 < c := by
    change 0 < (↑(Multiplicative.ofAdd (-((n + 1 : ℕ) : ℤ))) :
      WithZero (Multiplicative ℤ))
    simp
  have hf' : ∀ i ∈ A, c < v.intValuation (f i) := by
    intro i hi
    exact lt_of_not_ge (fun h => hf i hi
      ((v.intValuation_le_pow_iff_mem (f i) (n + 1)).mp h))
  have hg' : ∀ j ∈ B, v.intValuation (g j) ≤ c := by
    intro j hj
    exact (v.intValuation_le_pow_iff_mem (g j) (n + 1)).mpr (hg j hj)
  have hr' : v.intValuation r = 1 := by
    exact (v.intValuation_eq_one_iff_mem_primeCompl r).mpr hr
  have hprod : v.intValuation (∏ j ∈ B, g j) <
      v.intValuation (r * ∏ i ∈ A, f i) := by
    rw [map_mul, hr', one_mul, map_prod, map_prod]
    calc
      (∏ j ∈ B, v.intValuation (g j)) ≤ ∏ _j ∈ B, c :=
        Finset.prod_le_prod' hg'
      _ = ∏ _i ∈ A, c := by rw [Finset.prod_const, Finset.prod_const, hc]
      _ < ∏ i ∈ A, v.intValuation (f i) :=
        Finset.prod_lt_prod_of_nonempty
          (fun _i _hi => hcpos) hf' (Finset.card_pos.mp ha)
  have hpow : v.intValuation ((∏ j ∈ B, g j) ^ p) <
      v.intValuation ((r * ∏ i ∈ A, f i) ^ p) := by
    rw [map_pow, map_pow]
    exact pow_lt_pow_left₀ hprod bot_le hp.ne'
  obtain ⟨d, hd'⟩ := hd
  have hle : v.intValuation ((r * ∏ i ∈ A, f i) ^ p) ≤
      v.intValuation ((∏ j ∈ B, g j) ^ p) := by
    rw [hd', map_mul]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (v.intValuation_le_one d) (show 0 ≤ v.intValuation ((∏ j ∈ B, g j) ^ p) from bot_le)
  exact (not_lt_of_ge hle) hpow

end NFUnique

open scoped NumberField
open IntermediateField

namespace NFUnique

set_option maxHeartbeats 1500000 in
lemma order_prime (L : Type*) [Field L] [NumberField L] [IsGalois ℚ L]
    (p : ℕ) [Fact p.Prime]
    (hc : Nat.card Gal(L/ℚ) = p ^ 2)
    (hcy : ¬ IsCyclic Gal(L/ℚ))
    (σ : Gal(L/ℚ)) (hs : σ ≠ 1) :
    orderOf σ = p := by
  have hp : p.Prime := Fact.out
  have hd : orderOf σ ∣ p ^ 2 := by
    rw [← hc]
    exact orderOf_dvd_natCard σ
  obtain ⟨k, hk, he⟩ := (Nat.dvd_prime_pow hp).mp hd
  interval_cases k
  · have h1 : orderOf σ = 1 := by simpa using he
    exact (hs (orderOf_eq_one_iff.mp h1)).elim
  · simpa using he
  · exact (hcy (isCyclic_of_orderOf_eq_card σ (he.trans hc.symm))).elim

lemma restrict_smul (L : Type*) [Field L] [NumberField L] [IsGalois ℚ L]
    (F : IntermediateField ℚ L) (τ : Gal(L/F)) (x : 𝓞 L) :
    (τ.restrictScalars ℚ) • x = τ • x := by
  rfl

set_option maxHeartbeats 1500000 in
lemma fixed_of_element (L : Type*) [Field L] [NumberField L] [IsGalois ℚ L]
    (p : ℕ) [Fact p.Prime]
    (hc : Nat.card Gal(L/ℚ) = p ^ 2)
    (hcy : ¬ IsCyclic Gal(L/ℚ))
    (σ : Gal(L/ℚ)) (hs : σ ≠ 1) :
    ∃ F : IntermediateField ℚ L,
      Module.finrank ℚ F = p ∧
      Nat.card Gal(L/F) = p ∧
      ∀ τ : Gal(L/F), τ ≠ 1 →
        Subgroup.zpowers (τ.restrictScalars ℚ) = Subgroup.zpowers σ := by
  have hp : p.Prime := Fact.out
  let H : Subgroup Gal(L/ℚ) := Subgroup.zpowers σ
  let F : IntermediateField ℚ L := IntermediateField.fixedField H
  have hH : Nat.card H = p := by
    dsimp only [H]
    rw [Nat.card_zpowers]
    exact order_prime L p hc hcy σ hs
  have hfix : F.fixingSubgroup = H := by
    exact IntermediateField.fixingSubgroup_fixedField H
  have hLF : Module.finrank F L = p := by
    calc
      Module.finrank F L = Nat.card H :=
        IntermediateField.finrank_fixedField_eq_card H
      _ = p := hH
  have hQL : Module.finrank ℚ L = p ^ 2 := by
    rw [← IsGalois.card_aut_eq_finrank ℚ L]
    exact hc
  have hQF : Module.finrank ℚ F = p := by
    apply Nat.mul_right_cancel hp.pos
    calc
      Module.finrank ℚ F * p =
          Module.finrank ℚ F * Module.finrank F L := by rw [hLF]
      _ = Module.finrank ℚ L := Module.finrank_mul_finrank ℚ F L
      _ = p ^ 2 := hQL
      _ = p * p := pow_two p
  have hGal : Nat.card Gal(L/F) = p := by
    calc
      Nat.card Gal(L/F) = Nat.card F.fixingSubgroup :=
        Nat.card_congr (IntermediateField.fixingSubgroupEquiv F).symm.toEquiv
      _ = Nat.card H := by rw [hfix]
      _ = p := hH
  refine ⟨F, hQF, hGal, ?_⟩
  intro τ hτ
  have hτmem : τ.restrictScalars ℚ ∈ H := by
    rw [← hfix]
    exact ((IntermediateField.fixingSubgroupEquiv F).symm τ).property
  have hτne : τ.restrictScalars ℚ ≠ 1 := by
    intro he
    apply hτ
    apply AlgEquiv.ext
    intro x
    exact DFunLike.congr_fun he x
  have hτcard : Nat.card (Subgroup.zpowers (τ.restrictScalars ℚ)) = p := by
    rw [Nat.card_zpowers]
    exact order_prime L p hc hcy (τ.restrictScalars ℚ) hτne
  have hle : Subgroup.zpowers (τ.restrictScalars ℚ) ≤ H :=
    Subgroup.zpowers_le.mpr hτmem
  change Subgroup.zpowers (τ.restrictScalars ℚ) = H
  apply Subgroup.eq_of_le_of_card_ge hle
  exact le_of_eq (hH.trans hτcard.symm)

end NFUnique

open scoped NumberField

namespace NFUnique

set_option maxHeartbeats 1500000 in
lemma step (L : Type*) [Field L] [NumberField L] [IsGalois ℚ L]
    (p : ℕ) [Fact p.Prime] (Q : Ideal (𝓞 L)) [Q.IsMaximal]
    (hc : Nat.card Gal(L/ℚ) = p ^ 2) (hn : Ideal.absNorm Q = p)
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 L)) (hv : v.asIdeal = Q)
    (x : 𝓞 L) (hx : v.intValuation x = WithZero.exp (-1 : ℤ))
    (n : ℕ) (npos : 0 < n) (ht : (Q ^ n).inertia Gal(L/ℚ) = ⊤) :
    ∃ τ : Gal(L/ℚ), τ ≠ 1 ∧ τ ∈ (Q^(n+1)).inertia Gal(L/ℚ) := by
  letI : Finite (𝓞 L ⧸ Q) := Nat.finite_of_card_ne_zero (show Nat.card (𝓞 L ⧸ Q) ≠ 0 from (show Nat.card (𝓞 L ⧸ Q) = p from hn).trans_ne (Fact.out : p.Prime).ne_zero)
  letI := Fintype.ofFinite (𝓞 L ⧸ Q)
  letI := Ideal.Quotient.field Q
  have hq : Nat.card (𝓞 L ⧸ Q) = p := by
    exact hn
  have hp : 1 < p := (Fact.out : Nat.Prime p).one_lt
  have hpp : p < p^2 := by
    simpa using Nat.pow_lt_pow_right hp (show 1 < 2 by decide)
  have hfull (H : Subgroup Gal(L/ℚ)) (hH : H = ⊤) :
      Nat.card H = p^2 := by
    subst H
    exact (Nat.card_congr Subgroup.topEquiv.toEquiv).trans hc
  by_cases h1 : n = 1
  · subst n
    rw [pow_one] at ht
    obtain ⟨f, _, hf⟩ :=
      Ideal.inertiaUnitsHom_generic (G := Gal(L/ℚ)) Q hv x hx
    have hle : Nat.card (𝓞 L ⧸ Q)ˣ ≤ Nat.card (𝓞 L ⧸ Q) := by
      exact Nat.card_le_card_of_injective
        (fun u : (𝓞 L ⧸ Q)ˣ => (u : 𝓞 L ⧸ Q))
        (fun _ _ e => Units.ext e)
    have hlt : Nat.card (𝓞 L ⧸ Q)ˣ < Nat.card (Q.inertia Gal(L/ℚ)) := by
      rw [hfull _ ht]
      exact lt_of_le_of_lt (hle.trans_eq hq) hpp
    obtain ⟨g, hg, hfg⟩ := exists_nontrivial_ker f hlt
    have hmem : g ∈ f.ker := hfg
    rw [hf] at hmem
    exact ⟨g.val, fun e => hg (Subtype.ext e), hmem⟩
  · have h2 : 2 ≤ n := by omega
    obtain ⟨f, hf⟩ :=
      Ideal.exists_inertiaAddHom_generic (G := Gal(L/ℚ)) Q hv x hx n h2
    have hlt : Nat.card (Multiplicative (𝓞 L ⧸ Q)) <
        Nat.card ((Q^n).inertia Gal(L/ℚ)) := by
      rw [hfull _ ht]
      change Nat.card (𝓞 L ⧸ Q) < p^2
      rw [hq]
      exact hpp
    obtain ⟨g, hg, hfg⟩ := exists_nontrivial_ker f hlt
    have hmem : g ∈ f.ker := hfg
    rw [hf] at hmem
    exact ⟨g.val, fun e => hg (Subtype.ext e), hmem⟩

end NFUnique

open scoped NumberField

namespace NFUnique

set_option maxHeartbeats 1500000 in
private lemma subalgebra_mem_of_mul_mem
    (K : Type*) [Field K] (E : Type*) [Field E] [Algebra K E]
    [FiniteDimensional K E] (B : Subalgebra K E) (z d : E)
    (hd : d ≠ 0) (hdB : d ∈ B) (hzd : z * d ∈ B) : z ∈ B := by
  letI : FiniteDimensional K B :=
    FiniteDimensional.of_injective B.val.toLinearMap Subtype.val_injective
  let D : B := ⟨d, hdB⟩
  let f : B →ₗ[K] B :=
    { toFun := fun t => t * D
      map_add' := fun a b => add_mul a b D
      map_smul' := fun c a => smul_mul_assoc c a D }
  have hinj : Function.Injective f := by
    intro a b hab
    apply Subtype.ext
    apply mul_right_cancel₀ hd
    exact congrArg (fun t : B => (t : E)) hab
  have hsurj : Function.Surjective f :=
    (LinearMap.injective_iff_surjective (f := f)).mp hinj
  obtain ⟨t, ht⟩ := hsurj (⟨z * d, hzd⟩ : B)
  have heq : (t : E) * d = z * d :=
    congrArg (fun a : B => (a : E)) ht
  have ht' : (t : E) = z := mul_right_cancel₀ hd heq
  exact ht' ▸ t.property

set_option maxHeartbeats 1500000 in
lemma primitive_local (L : Type*) [Field L] [NumberField L]
    (F : IntermediateField ℚ L) (x : 𝓞 L) (r : ℤ)
    (hr : (r : 𝓞 L) ≠ 0)
    (hgen : ∀ y : 𝓞 L,
      (r : 𝓞 L) * y ∈ Algebra.adjoin ℤ ({x} : Set (𝓞 L))) :
    Algebra.adjoin F ({(x : L)} : Set L) = ⊤ ∧
      (r : 𝓞 L) ∈ conductor (𝓞 F) x := by
  have hle : Algebra.adjoin ℤ ({x} : Set (𝓞 L)) ≤
      (Algebra.adjoin (𝓞 F) ({x} : Set (𝓞 L))).restrictScalars ℤ := by
    apply Algebra.adjoin_le
    intro a ha
    exact Algebra.subset_adjoin ha
  have hgenF : ∀ y : 𝓞 L,
      (r : 𝓞 L) * y ∈ Algebra.adjoin (𝓞 F) ({x} : Set (𝓞 L)) := by
    intro y
    exact hle (hgen y)
  refine ⟨?_, mem_conductor_iff.mpr hgenF⟩
  let A : Subalgebra F L := Algebra.adjoin F ({(x : L)} : Set L)
  let B : Subalgebra ℚ L := A.restrictScalars ℚ
  let i : (𝓞 L) →ₐ[ℤ] L := IsScalarTower.toAlgHom ℤ (𝓞 L) L
  have hleB : Algebra.adjoin ℤ ({x} : Set (𝓞 L)) ≤
      (B.restrictScalars ℤ).comap i := by
    apply Algebra.adjoin_le
    intro a ha
    rw [Set.mem_singleton_iff] at ha
    subst a
    change (x : L) ∈ Algebra.adjoin F ({(x : L)} : Set L)
    exact Algebra.subset_adjoin (Set.mem_singleton (x : L))
  have hmul : ∀ y : 𝓞 L,
      algebraMap (𝓞 L) L ((r : 𝓞 L) * y) ∈ B := by
    intro y
    exact hleB (hgen y)
  have hinj : Function.Injective (algebraMap (𝓞 L) L) :=
    IsFractionRing.injective (𝓞 L) L
  apply top_unique
  intro z _
  change z ∈ B
  obtain ⟨⟨a, b⟩, hab⟩ :=
    IsLocalization.surj (nonZeroDivisors (𝓞 L)) z
  change z * algebraMap (𝓞 L) L (b : 𝓞 L) =
    algebraMap (𝓞 L) L a at hab
  have hb : (b : 𝓞 L) ≠ 0 :=
    mem_nonZeroDivisors_iff_ne_zero.mp b.property
  let d : L := algebraMap (𝓞 L) L ((r : 𝓞 L) * (b : 𝓞 L))
  have hd : d ≠ 0 := by
    intro h
    apply mul_ne_zero hr hb
    apply hinj
    rw [map_zero]
    exact h
  have hdB : d ∈ B := hmul (b : 𝓞 L)
  have hzd : z * d ∈ B := by
    have heq : z * d = algebraMap (𝓞 L) L ((r : 𝓞 L) * a) := by
      dsimp only [d]
      rw [map_mul, map_mul, ← mul_assoc,
        mul_comm z (algebraMap (𝓞 L) L (r : 𝓞 L)), mul_assoc, hab]
    rw [heq]
    exact hmul a
  exact subalgebra_mem_of_mul_mem ℚ L B z d hd hdB hzd

end NFUnique

namespace NFUnique

open scoped NumberField

set_option maxHeartbeats 1500000 in
open scoped Classical in
lemma rel_div (L : Type*) [Field L] [NumberField L]
    (F E : IntermediateField ℚ L) [IsGalois F L] [IsGalois E L]
    (x : 𝓞 L) (r : ℤ) (hr : (r : 𝓞 L) ≠ 0)
    (hgen : ∀ y : 𝓞 L, (r : 𝓞 L) * y ∈
      Algebra.adjoin ℤ ({x} : Set (𝓞 L)))
    (p : ℕ)
    (he : differentIdeal (𝓞 F) (𝓞 L) ^ p =
      differentIdeal (𝓞 E) (𝓞 L) ^ p) :
    (∏ σ ∈ (Finset.univ : Finset Gal(L/E)).erase 1, (x - σ • x)) ^ p ∣
      ((r : 𝓞 L) *
        ∏ σ ∈ (Finset.univ : Finset Gal(L/F)).erase 1, (x - σ • x)) ^ p := by
  obtain ⟨hE, hrE⟩ := primitive_local L E x r hr hgen
  have hF := (primitive_local L F x r hr hgen).1
  have hdF : Polynomial.aeval x
      (Polynomial.derivative (minpoly (𝓞 F) x)) ∈
      differentIdeal (𝓞 F) (𝓞 L) :=
    aeval_derivative_mem_differentIdeal
      (A := 𝓞 F) (B := 𝓞 L) (K := F) (L := L) x hF
  have hcE : conductor (𝓞 E) x * differentIdeal (𝓞 E) (𝓞 L) =
      Ideal.span {Polynomial.aeval x
        (Polynomial.derivative (minpoly (𝓞 E) x))} :=
    conductor_mul_differentIdeal
      (A := 𝓞 E) (B := 𝓞 L) (K := E) (L := L) x hE
  rw [← derivProd L E x hE, ← derivProd L F x hF,
    ← Ideal.mem_span_singleton, ← Ideal.span_singleton_pow,
    ← hcE, mul_pow, mul_pow, ← he]
  apply Ideal.mul_mem_mul
  · apply Ideal.pow_mem_pow
    exact hrE
  · apply Ideal.pow_mem_pow
    exact hdF

end NFUnique
