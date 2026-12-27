/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch9.Proposition_9_8

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace NFPrimary
open NumberField IntermediateField NFUnique
open scoped NumberField
variable (p : ℕ) [Fact p.Prime]

set_option maxHeartbeats 1900000 in
set_option backward.defeqAttrib.useBackward true in
lemma odd_model (r : ℕ) (p : ℕ) [Fact p.Prime] [NeZero p] (ho : Odd p) :
    ∃ E : IntermediateField ℚ (CyclotomicField (p ^ (r+1)) ℚ),
      Module.finrank ℚ E = p^r ∧
      IsAbelianGalois ℚ E ∧
      (∀ q : ℕ, q.Prime → q ≠ p →
        Algebra.IsUnramifiedIn (𝓞 E)
          (Ideal.span ({(q : ℤ)} : Set ℤ))) := by
  let L := CyclotomicField (p ^ (r+1)) ℚ
  letI : IsCyclotomicExtension {p ^ (r+1)} ℚ L := CyclotomicField.isCyclotomicExtension _ _
  letI : IsAbelianGalois ℚ L := IsCyclotomicExtension.isAbelianGalois {p^(r+1)} ℚ L
  have hp : p.Prime := Fact.out
  have hp2 : p ≠ 2 := by
    obtain ⟨k, hk⟩ := ho
    omega
  have hpm : 0 < p - 1 := by
    have := hp.two_le
    omega
  have htot : Nat.totient (p ^ (r+1)) = p^r * (p - 1) := by
    rw [Nat.totient_prime_pow hp (by omega : 0 < r+1)]
    simp
  have hirr : Irreducible (Polynomial.cyclotomic (p ^ (r+1)) ℚ) :=
    Polynomial.cyclotomic.irreducible_rat (NeZero.pos (p ^ (r+1)))
  let e : (L ≃ₐ[ℚ] L) ≃* (ZMod (p ^ (r+1)))ˣ := by
    apply IsCyclotomicExtension.autEquivPow
    exact hirr
  letI : IsCyclic (ZMod (p ^ (r+1)))ˣ :=
    ZMod.isCyclic_units_of_prime_pow p hp hp2 (r+1)
  have hcard : Nat.card (ZMod (p ^ (r+1)))ˣ = p^r * (p - 1) := by
    rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient, htot]
  obtain ⟨τ, hτ⟩ :=
    (isCyclic_iff_exists_orderOf_eq_natCard
      (α := (ZMod (p ^ (r+1)))ˣ)).mp inferInstance
  let σ : L ≃ₐ[ℚ] L := e.symm τ
  have hσ : orderOf σ = p^r * (p - 1) := by
    change orderOf (e.symm τ) = p^r * (p - 1)
    rw [e.symm.orderOf_eq, hτ, hcard]
  let H : Subgroup (L ≃ₐ[ℚ] L) := Subgroup.zpowers (σ ^ (p^r))
  have hH : Nat.card H = p - 1 := by
    change Nat.card (Subgroup.zpowers (σ ^ (p^r))) = p - 1
    rw [Nat.card_zpowers, orderOf_pow' (x := σ) (pow_ne_zero r hp.ne_zero), hσ]
    rw [Nat.gcd_eq_right (dvd_mul_right (p^r) (p - 1))]
    exact Nat.mul_div_cancel_left (p - 1) (pow_pos hp.pos r)
  let E : IntermediateField ℚ L := fixedField H
  have hEL : Module.finrank E L = p - 1 := by
    change Module.finrank (fixedField H) L = p - 1
    rw [finrank_fixedField_eq_card, hH]
  have hL : Module.finrank ℚ L = p^r * (p - 1) := by
    rw [← htot]
    apply IsCyclotomicExtension.finrank
    exact hirr
  have hE : Module.finrank ℚ E = p^r := by
    apply Nat.eq_of_mul_eq_mul_right hpm
    calc
      Module.finrank ℚ E * (p - 1) =
          Module.finrank ℚ E * Module.finrank E L := by rw [hEL]
      _ = Module.finrank ℚ L := Module.finrank_mul_finrank ℚ E L
      _ = p^r * (p - 1) := hL
  refine ⟨E, hE, ?_, ?_⟩
  · exact IsAbelianGalois.of_algHom E.val
  · intro q hq hqp
    have hqz : Prime (q : ℤ) := Nat.prime_iff_prime_int.mp hq
    apply (NumberField.not_dvd_discr_iff_isUnramifiedIn E (𝓞 E) hqz).mp
    intro hd
    have hdL : (q : ℤ) ∣ NumberField.discr L :=
      dvd_trans hd (NumberField.discr_dvd_discr E L)
    rw [IsCyclotomicExtension.Rat.discr_prime_pow (p := p) (k := r+1)] at hdL
    rcases hqz.dvd_or_dvd hdL with hs | hpow
    · have hs' : (q : ℤ) ∣ -1 := hqz.dvd_of_dvd_pow hs
      exact hqz.not_dvd_one (by simpa using hs')
    · have hdiv : (q : ℤ) ∣ (p : ℤ) := hqz.dvd_of_dvd_pow hpow
      have hdiv' : q ∣ p := Int.natCast_dvd_natCast.mp hdiv
      exact hqp ((Nat.prime_dvd_prime_iff_eq hq hp).mp hdiv')

open scoped IsMulCommutative
set_option maxHeartbeats 1900000 in
lemma cyclic_prime (G : Type*) [Group G] [IsMulCommutative G] [Finite G]
    (k : ℕ) (hk : Nat.card G ∣ p ^ k)
    (hu : ∀ H J : Subgroup G, H.index = p → J.index = p → H = J) :
    IsCyclic G := by
  classical
  have hp := (Fact.out : p.Prime)
  have hp0 := hp.pos
  have extend (H : Subgroup G) (hne : H ≠ ⊤) :
      ∃ J : Subgroup G, J.index = p ∧ H ≤ J := by
    obtain ⟨n, _, hn⟩ := (Nat.dvd_prime_pow (Fact.out : p.Prime)).mp
      (H.index_dvd_card.trans hk)
    cases n with
    | zero => exact (hne (H.index_eq_one.mp (by simpa using hn))).elim
    | succ m =>
      have hc : Nat.card (G ⧸ H) = p ^ (m+1) := hn
      obtain ⟨S, hS⟩ := Sylow.exists_subgroup_card_pow_prime (G := G ⧸ H) p
        (n := m) (by rw [hc]; exact pow_dvd_pow _ (Nat.le_succ _))
      refine ⟨S.comap (QuotientGroup.mk' H), ?_, ?_⟩
      · rw [S.index_comap_of_surjective (QuotientGroup.mk'_surjective H)]
        have hx := S.index_mul_card
        rw [hS,hc,pow_succ'] at hx
        exact Nat.mul_right_cancel (by positivity) hx
      · intro a ha
        change (a : G ⧸ H) ∈ S
        rw [(QuotientGroup.eq_one_iff a).mpr ha]
        exact S.one_mem
  by_cases ht : (⊥ : Subgroup G) = ⊤
  · exact ⟨1, fun x => (show (⊥ : Subgroup G) ≤ Subgroup.zpowers 1 from bot_le)
      (by rw [ht]; exact Subgroup.mem_top x)⟩
  obtain ⟨J,hJ,_⟩ := extend ⊥ ht
  have hne : J ≠ ⊤ := by intro he; rw [he,Subgroup.index_top] at hJ; exact hp.ne_one hJ.symm
  obtain ⟨g,hg⟩ := SetLike.exists_of_lt (lt_top_iff_ne_top.mpr hne)
  refine ⟨g, fun x => ?_⟩
  change x ∈ Subgroup.zpowers g
  by_contra hx
  obtain ⟨M,hM,hgM⟩ := extend (Subgroup.zpowers g)
    (by intro h; rw [h] at hx; exact hx (Subgroup.mem_top _))
  rw [hu M J hM hJ] at hgM
  exact hg.2 (hgM (Subgroup.mem_zpowers g))

set_option maxHeartbeats 1900000 in
lemma odd_unique (ho : Odd p) (L : Type*) [Field L] [NumberField L] [IsAbelianGalois ℚ L]
    (hu : Away L p) (H J : Subgroup Gal(L/ℚ)) (hh : H.index = p) (hj : J.index = p) :
    H = J := by
  have degree (U : Subgroup Gal(L/ℚ)) (hi : U.index = p) :
      Module.finrank ℚ (fixedField U) = p := by
    apply Nat.mul_right_cancel (Nat.card_pos (α := U))
    rw [← hi, U.index_mul_card, IsGalois.card_aut_eq_finrank,
      ← finrank_fixedField_eq_card U, Module.finrank_mul_finrank]
  obtain ⟨E,_,_,_,he⟩ := NumberFieldText.Ch9.exists_cyclotomic_subfield_unique_onlyPrimeRamifies p ho
  have model (U : Subgroup Gal(L/ℚ)) (hi : U.index = p) : Nonempty (fixedField U ≃ₐ[ℚ] E) := by
    let A := fixedField U
    letI : IsAbelianGalois ℚ A := IsAbelianGalois.of_algHom A.val
    exact he A (degree U hi) (only_of_away A p (away_hom A L A.val p hu)
      ((degree U hi).trans_ne (Fact.out : p.Prime).ne_one))
  obtain ⟨a⟩ := model H hh
  obtain ⟨b⟩ := model J hj
  let A := fixedField H
  let B := fixedField J
  letI : IsAbelianGalois ℚ A := IsAbelianGalois.of_algHom A.val
  let f : A →ₐ[ℚ] L := B.val.comp (a.trans b.symm).toAlgHom
  have hle : A ≤ B := by
    have hf : f.fieldRange = A := AlgHom.fieldRange_of_normal f
    exact hf.symm.trans_le (show f.fieldRange ≤ B from by
      rintro _ ⟨x,rfl⟩; exact (a.trans b.symm x).2)
  have h := IntermediateField.eq_of_le_of_finrank_le hle
    (le_of_eq ((degree J hj).trans (degree H hh).symm))
  simpa only [A,B,fixingSubgroup_fixedField] using congrArg
    (fun F : IntermediateField ℚ L => F.fixingSubgroup) h

open NFReal
set_option maxHeartbeats 1900000 in
lemma odd_embed (ho : Odd p) (r : ℕ) (K : Type*) [Field K] [NumberField K]
    [IsAbelianGalois ℚ K] (kd : Module.finrank ℚ K = p ^ r) (hram : Away K p) :
    Nonempty (K →ₐ[ℚ] CyclotomicField (p^(r+1)) ℚ) := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  obtain ⟨E,ed,ea,haway⟩ := odd_model r p ho
  obtain ⟨L, fL, nL, gL, A, B, ⟨a⟩, ⟨b⟩, hs⟩ := joint K E
  have ha : Module.finrank ℚ A = p^r := a.toLinearEquiv.finrank_eq.symm.trans kd
  have hb : Module.finrank ℚ B = p^r := b.toLinearEquiv.finrank_eq.symm.trans ed
  letI : IsAbelianGalois ℚ A := IsAbelianGalois.of_algHom a.symm.toAlgHom
  letI : IsAbelianGalois ℚ B := IsAbelianGalois.of_algHom b.symm.toAlgHom
  obtain ⟨hab, hc, hexp⟩ := comp_control L (p^r) A B ha hb hs
  have hu := away_sup L p A B (away_hom A K a.symm.toAlgHom p hram)
    (away_hom B E b.symm.toAlgHom p haway) hs
  rw [← pow_mul] at hc
  have hcy := cyclic_prime p Gal(L/ℚ) (r*2) hc (odd_unique p ho L hu)
  obtain ⟨σ,hσ⟩ := (isCyclic_iff_exists_orderOf_eq_natCard (α := Gal(L/ℚ))).mp hcy
  have hd : Module.finrank ℚ L ∣ p^r := by
    rw [← IsGalois.card_aut_eq_finrank, ← hσ]
    exact orderOf_dvd_of_pow_eq_one (hexp σ)
  have hge : p^r ∣ Module.finrank ℚ L :=
    ⟨Module.finrank A L,by rw [← ha, Module.finrank_mul_finrank]⟩
  have he := Nat.dvd_antisymm hd hge
  have hAB : A = B := (intermediate_eq_top_of_finrank_eq L A _ (by positivity) ha he).trans
    (intermediate_eq_top_of_finrank_eq L B _ (by positivity) hb he).symm
  subst B
  exact ⟨E.val.comp (a.trans b.symm).toAlgHom⟩

set_option maxHeartbeats 1900000 in
lemma real_or_complex (K : Type*) [Field K] [NumberField K] [IsGalois ℚ K] :
    IsTotallyReal K ∨ IsTotallyComplex K := by
  by_cases ht : IsTotallyReal K
  · exact Or.inl ht
  right
  constructor
  intro v
  apply InfinitePlace.not_isReal_iff_isComplex.mp
  intro h
  apply ht
  constructor
  intro w
  obtain ⟨σ,rfl⟩ := InfinitePlace.exists_smul_eq_of_comap_eq
    (show v.comap (algebraMap ℚ K) = w.comap (algebraMap ℚ K) from Subsingleton.elim _ _)
  exact InfinitePlace.isReal_smul_iff.mpr h

set_option maxHeartbeats 1900000 in
lemma two_embed (r : ℕ) (K : Type*) [Field K] [NumberField K] [IsAbelianGalois ℚ K]
    (kd : Module.finrank ℚ K = 2 ^ r) (hu : Away K 2) :
    Nonempty (K →ₐ[ℚ] CyclotomicField (2^(r+2)) ℚ) := by
  by_cases hr : r = 0
  · subst r
    rw [pow_zero] at kd
    have h := (IntermediateField.bot_eq_top_iff_finrank_eq_one (F := ℚ) (E := K)).mpr kd
    let e := (IntermediateField.topEquiv (F := ℚ) (E := K)).symm.trans
      ((IntermediateField.equivOfEq h.symm).trans (IntermediateField.botEquiv ℚ K))
    exact ⟨(Algebra.ofId ℚ _).comp e.toAlgHom⟩
  rcases real_or_complex K with ht|ht
  · have hram : OnlyTwoRamifiesIn K := by
      have h := only_of_away K 2 hu (kd.trans_ne (ne_of_gt (one_lt_pow₀ (by decide) hr)))
      exact ⟨hu,(ramifies_iff_not_isUnramifiedIn 2 K).mpr ((h 2 Nat.prime_two).mpr rfl)⟩
    obtain ⟨e⟩ := to_real_model r (Nat.pos_of_ne_zero hr) K ⟨inferInstance,ht,kd⟩ hram
    exact ⟨(IsScalarTower.toAlgHom ℚ (realCyclotomicPow r) (CyclotomicField (2^(r+2)) ℚ)).comp e.toAlgHom⟩
  · exact NFComplex.embed_cyclo r (Nat.pos_of_ne_zero hr) K kd hu
end NFPrimary
