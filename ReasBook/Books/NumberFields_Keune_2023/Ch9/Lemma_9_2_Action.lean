/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import Mathlib.Tactic
public import Mathlib.NumberTheory.NumberField.Discriminant.Different
public import Mathlib.NumberTheory.RamificationInertia.Galois
public import NumberFields_Keune_2023.Ch7.Proposition_7_116_Coordinate

@[expose] public noncomputable section

namespace NumberFieldText.Ch9

open Ideal
open scoped Pointwise

variable {S G : Type*} [CommRing S] [Group G] [MulSemiringAction G S]

def actAdd (S : Type*) [CommRing S] [MulSemiringAction G S]
    (σ : G) : AddMonoid.End S where
  toFun := fun x : S => σ • x
  map_zero' := smul_zero σ
  map_add' := fun x y : S => smul_add σ x y

lemma actAdd_pow (σ : G) (n : ℕ) (x : S) :
    (actAdd S σ ^ n) x = σ ^ n • x := by
  induction n with
  | zero =>
      rw [pow_zero, pow_zero, one_smul]
      rfl
  | succ n ih =>
      rw [pow_succ', pow_succ' σ]
      change σ • ((actAdd S σ ^ n) x) = (σ * σ ^ n) • x
      rw [ih, mul_smul]

set_option maxHeartbeats 1700000 in
lemma raise_one (P : Ideal S) (σ : G) (d : ℕ)
    (hs : σ ∈ (P ^ (d + 1)).inertia G)
    (n : ℕ) (hn : 0 < n) (x : S) (hx : x ∈ P ^ n) :
    σ • x - x ∈ P ^ (n + d) := by
  have hσ : ∀ y : S, σ • y - y ∈ P ^ (d + 1) := hs
  induction n generalizing x with
  | zero =>
      omega
  | succ n ih =>
      cases n with
      | zero =>
          rw [Nat.zero_add, Nat.add_comm 1 d]
          exact hσ x
      | succ n =>
          rw [pow_succ] at hx
          have hmul : ∀ (a : S), a ∈ P ^ (n + 1) →
              ∀ (b : S), b ∈ P →
                σ • (a * b) - a * b ∈ P ^ (n + 1 + 1 + d) := by
            intro a ha b hb
            have ha' : σ • a - a ∈ P ^ (n + 1 + d) :=
              ih (Nat.succ_pos n) a ha
            have hb' : σ • b - b ∈ P ^ (d + 1) := hσ b
            have hle : P ^ (d + 1) ≤ P := by
              calc
                P ^ (d + 1) ≤ P ^ 1 := by
                  apply Ideal.pow_le_pow_right
                  omega
                _ = P := pow_one P
            have hσb : σ • b ∈ P := by
              have h : σ • b - b + b ∈ P :=
                P.add_mem (hle hb') hb
              rwa [sub_add_cancel] at h
            have h₁ : (σ • a - a) * (σ • b) ∈
                P ^ (n + 1 + 1 + d) := by
              rw [show n + 1 + 1 + d = (n + 1 + d) + 1 by omega,
                pow_succ]
              exact Ideal.mul_mem_mul ha' hσb
            have h₂ : a * (σ • b - b) ∈ P ^ (n + 1 + 1 + d) := by
              rw [show n + 1 + 1 + d = (n + 1) + (d + 1) by omega,
                pow_add]
              exact Ideal.mul_mem_mul ha hb'
            rw [smul_mul' σ a b,
              show (σ • a) * (σ • b) - a * b =
                (σ • a - a) * (σ • b) + a * (σ • b - b) by ring]
            exact (P ^ (n + 1 + 1 + d)).add_mem h₁ h₂
          refine Submodule.mul_induction_on hx ?_ ?_
          · exact hmul
          · intro a b ha hb
            rw [smul_add, add_sub_add_comm]
            exact (P ^ (n + 1 + 1 + d)).add_mem ha hb

set_option maxHeartbeats 1700000 in
lemma raise_iterate (P : Ideal S) (σ : G) (d : ℕ)
    (hs : σ ∈ (P ^ (d + 1)).inertia G)
    (n : ℕ) (hn : 0 < n) (x : S) (hx : x ∈ P ^ n) (j : ℕ) :
    ((actAdd S σ - 1) ^ j) x ∈ P ^ (n + j * d) := by
  induction j with
  | zero =>
      rw [pow_zero, Nat.zero_mul, Nat.add_zero]
      exact hx
  | succ j ih =>
      rw [pow_succ', Nat.succ_mul, ← Nat.add_assoc]
      change σ • (((actAdd S σ - 1) ^ j) x) -
        ((actAdd S σ - 1) ^ j) x ∈ P ^ (n + j * d + d)
      exact raise_one P σ d hs (n + j * d) (by omega)
        (((actAdd S σ - 1) ^ j) x) ih

end NumberFieldText.Ch9

namespace NumberFieldText.Ch9

open Module
open scoped NumberField Pointwise

noncomputable section

variable (K : Type*) [Field K] [NumberField K] [IsGalois ℚ K]

set_option maxHeartbeats 1700000 in
lemma cyclic_trace (p : ℕ) [Fact p.Prime]
    (hdeg : finrank ℚ K = p) (σ : Gal(K/ℚ)) (hs : σ ≠ 1)
    (x : 𝓞 K) :
    (Algebra.intTrace ℤ (𝓞 K) x : 𝓞 K) =
      ∑ i ∈ Finset.range p, (actAdd (𝓞 K) σ ^ i) x := by
  classical
  have hp : p.Prime := Fact.out
  have hcard : Nat.card Gal(K/ℚ) = p := by
    rw [IsGalois.card_aut_eq_finrank, hdeg]
  have hdvd : orderOf σ ∣ p := by
    rw [← hcard]
    exact orderOf_dvd_natCard σ
  have hord : orderOf σ = p := by
    rcases (Nat.dvd_prime hp).mp hdvd with h | h
    · exact (hs (orderOf_eq_one_iff.mp h)).elim
    · exact h
  let f : Fin p → Gal(K/ℚ) := fun i => σ ^ (i : ℕ)
  have hinj : Function.Injective f := by
    intro i j hij
    change σ ^ (i : ℕ) = σ ^ (j : ℕ) at hij
    rw [pow_eq_pow_iff_modEq, hord] at hij
    apply Fin.ext
    change (i : ℕ) % p = (j : ℕ) % p at hij
    rwa [Nat.mod_eq_of_lt i.isLt, Nat.mod_eq_of_lt j.isLt] at hij
  have hcard' : Fintype.card (Fin p) = Fintype.card Gal(K/ℚ) := by
    rw [Fintype.card_fin, ← Nat.card_eq_fintype_card, hcard]
  have hbij : Function.Bijective f := by
    exact (Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, hcard'⟩
  let e : Fin p ≃ Gal(K/ℚ) := Equiv.ofBijective f hbij
  apply FaithfulSMul.algebraMap_injective (𝓞 K) K
  rw [map_intCast, map_sum]
  calc
    (Algebra.intTrace ℤ (𝓞 K) x : K) =
        algebraMap ℚ K (algebraMap ℤ ℚ (Algebra.intTrace ℤ (𝓞 K) x)) := by
      simp
    _ = algebraMap ℚ K (Algebra.trace ℚ K (algebraMap (𝓞 K) K x)) := by
      rw [Algebra.algebraMap_intTrace (K := ℚ) (L := K)]
    _ = ∑ τ : Gal(K/ℚ), τ (algebraMap (𝓞 K) K x) := by
      rw [trace_eq_sum_automorphisms]
    _ = ∑ i : Fin p, e i (algebraMap (𝓞 K) K x) := by
      exact (e.sum_comp (fun τ : Gal(K/ℚ) =>
        τ (algebraMap (𝓞 K) K x))).symm
    _ = ∑ i ∈ Finset.range p,
        algebraMap (𝓞 K) K ((actAdd (𝓞 K) σ ^ i) x) := by
      rw [← Fin.sum_univ_eq_sum_range]
      apply Finset.sum_congr rfl
      intro i _
      rw [actAdd_pow]
      rfl

set_option maxHeartbeats 1700000 in
lemma nontrivial_aut (p : ℕ) [Fact p.Prime]
    (hdeg : finrank ℚ K = p) :
    ∃ σ : Gal(K/ℚ), σ ≠ 1 := by
  classical
  have hp : p.Prime := Fact.out
  have hcard : Nat.card Gal(K/ℚ) = p := by
    rw [IsGalois.card_aut_eq_finrank, hdeg]
  have hlt : 1 < Fintype.card Gal(K/ℚ) := by
    rw [← Nat.card_eq_fintype_card, hcard]
    exact hp.one_lt
  letI : Nontrivial Gal(K/ℚ) :=
    Fintype.one_lt_card_iff_nontrivial.mp hlt
  exact exists_ne (1 : Gal(K/ℚ))

end

end NumberFieldText.Ch9

open Ideal Module
open scoped Pointwise NumberField

namespace NumberFieldText.Ch9

variable (K : Type*) [Field K] [NumberField K] [IsGalois ℚ K]
  (p : ℕ) [Fact p.Prime] (P : Ideal (𝓞 K)) [P.IsMaximal]

set_option maxHeartbeats 1700000 in
lemma normP (hdeg : Module.finrank ℚ K = p)
    (hP : Ideal.span ({(p : 𝓞 K)} : Set (𝓞 K)) = P ^ p) :
    Ideal.absNorm P = p := by
  have hp : p.Prime := Fact.out
  have h := congrArg (Ideal.absNorm : Ideal (𝓞 K) → ℕ) hP
  rw [Ideal.absNorm_span_natCast, NumberField.RingOfIntegers.rank,
    hdeg, map_pow] at h
  rcases lt_trichotomy (Ideal.absNorm P) p with hlt | heq | hgt
  · exact False.elim ((Nat.pow_lt_pow_left hlt hp.ne_zero).ne h.symm)
  · exact heq
  · exact False.elim ((Nat.pow_lt_pow_left hgt hp.ne_zero).ne h)

set_option maxHeartbeats 1700000 in
lemma wild_all (hdeg : Module.finrank ℚ K = p)
    (hP : Ideal.span ({(p : 𝓞 K)} : Set (𝓞 K)) = P ^ p) :
    (P ^ 2).inertia Gal(K/ℚ) = ⊤ := by
  classical
  have hp : p.Prime := Fact.out
  have hn : Ideal.absNorm P = p := normP K p P hdeg hP
  have hP0 : P ≠ ⊥ := by
    intro he
    have hz : Ideal.absNorm P = 0 := by rw [he]; exact map_zero Ideal.absNorm
    exact hp.ne_zero (hn.symm.trans hz)
  let Zp : Ideal ℤ := Ideal.span {(p : ℤ)}
  have hpZ : Prime (p : ℤ) := by
    exact Int.prime_iff_natAbs_prime.mpr (by simpa using hp)
  have hZp0 : Zp ≠ ⊥ := by
    exact Ideal.span_singleton_eq_bot.not.mpr hpZ.ne_zero
  letI hZpPrime : Zp.IsPrime :=
    (Ideal.span_singleton_prime hpZ.ne_zero).mpr hpZ
  letI hZpMax : Zp.IsMaximal := hZpPrime.isMaximal hZp0
  have hmap : Ideal.map (algebraMap ℤ (𝓞 K)) Zp = P ^ p := by
    unfold Zp
    rw [Ideal.map_span, Set.image_singleton, map_natCast]
    exact hP
  letI hOver : P.LiesOver Zp := by
    apply (Ideal.liesOver_span_iff
      (P := P) (Ideal.IsMaximal.ne_top inferInstance) hpZ).mpr
    rw [map_natCast]
    have hm : (p : 𝓞 K) ∈ P ^ p := by
      rw [← hP]
      exact Ideal.subset_span (Set.mem_singleton _)
    exact Ideal.pow_le_self hp.ne_zero hm
  have hmap0 : Ideal.map (algebraMap ℤ (𝓞 K)) Zp ≠ ⊥ := by
    rw [hmap]
    exact pow_ne_zero p hP0
  have he : P.ramificationIdx ℤ = p := by
    rw [Ideal.IsDedekindDomain.ramificationIdx_eq_multiplicity Zp P hmap0, hmap]
    · apply multiplicity_eq_of_dvd_of_not_dvd (dvd_refl (P ^ p))
      intro hd
      have hd' : Ideal.absNorm (P ^ (p + 1)) ∣
          Ideal.absNorm (P ^ p) := map_dvd Ideal.absNorm hd
      rw [map_pow, map_pow, hn] at hd'
      exact (Nat.not_le_of_gt
        (Nat.pow_lt_pow_right hp.one_lt (Nat.lt_succ_self p)))
        (Nat.le_of_dvd (pow_pos hp.pos p) hd')
  have hcard : Nat.card (P.inertia Gal(K/ℚ)) = p := by
    rw [Ideal.card_inertia_eq_ramificationIdxIn
      (G := Gal(K/ℚ)) Zp P,
      Ideal.ramificationIdxIn_eq_ramificationIdx Zp P Gal(K/ℚ)]
    exact he
  have hgal : Nat.card Gal(K/ℚ) = p := by
    rw [IsGalois.card_aut_eq_finrank, hdeg]
  have htop : P.inertia Gal(K/ℚ) = ⊤ := by
    apply Subgroup.eq_top_of_card_eq
    simpa only [← Nat.card_eq_fintype_card] using hcard.trans hgal.symm
  have hqcard : Nat.card (𝓞 K ⧸ P) = p := by
    exact hn
  letI : Finite (𝓞 K ⧸ P) :=
    Nat.finite_of_card_ne_zero (by rw [hqcard]; exact hp.ne_zero)
  letI : Fintype (𝓞 K ⧸ P) := Fintype.ofFinite _
  letI : Field (𝓞 K ⧸ P) := Ideal.Quotient.field P
  have hunits : Nat.card (𝓞 K ⧸ P)ˣ = p - 1 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_units,
      ← Nat.card_eq_fintype_card, hqcard]
  let v : IsDedekindDomain.HeightOneSpectrum (𝓞 K) :=
    ⟨P, inferInstance, hP0⟩
  obtain ⟨π, hπ⟩ := v.intValuation_exists_uniformizer
  obtain ⟨f, _, hker⟩ :=
    Ideal.inertiaUnitsHom_generic (G := Gal(K/ℚ)) P
      (v := v) rfl π hπ
  have hf : ∀ σ : P.inertia Gal(K/ℚ), f σ = 1 := by
    intro σ
    have hd₁ : orderOf (f σ) ∣ p := by
      rw [← hcard]
      exact dvd_trans (orderOf_map_dvd f σ) (orderOf_dvd_natCard σ)
    have hd₂ : orderOf (f σ) ∣ p - 1 := by
      rw [← hunits]
      exact orderOf_dvd_natCard (f σ)
    have hd : orderOf (f σ) ∣ 1 := by
      have hs := Nat.dvd_sub hd₁ hd₂
      have heq : p - (p - 1) = 1 := by
        have := hp.pos
        omega
      rwa [heq] at hs
    exact orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_one hd)
  apply top_unique
  intro σ _
  have hσ : σ ∈ P.inertia Gal(K/ℚ) := by
    rw [htop]
    exact Subgroup.mem_top σ
  have hk : (⟨σ, hσ⟩ : P.inertia Gal(K/ℚ)) ∈ f.ker := by
    exact MonoidHom.mem_ker.mpr (hf ⟨σ, hσ⟩)
  rw [hker] at hk
  exact hk

end NumberFieldText.Ch9

namespace NumberFieldText.Ch9

open Ideal Module NumberField
open scoped NumberField

variable (K : Type*) [Field K] [NumberField K]
variable (p : ℕ) [Fact p.Prime]
variable (P : Ideal (𝓞 K)) [P.IsMaximal]

set_option maxHeartbeats 1700000 in
lemma cancel_p
    (hP : Ideal.span ({(p : 𝓞 K)} : Set (𝓞 K)) = P ^ p)
    (x : 𝓞 K) (n : ℕ)
    (hx : (p : 𝓞 K) * x ∈ P ^ (p + n)) :
    x ∈ P ^ n := by
  have hp : p.Prime := Fact.out
  have hp0 : (p : 𝓞 K) ≠ 0 := by
    exact_mod_cast hp.ne_zero
  rw [pow_add, ← hP, Ideal.mem_span_singleton_mul] at hx
  obtain ⟨z, hz, heq⟩ := hx
  have hzx : z = x := mul_left_cancel₀ hp0 heq
  exact hzx ▸ hz

set_option maxHeartbeats 1700000 in
lemma int_in_prime
    (hP : Ideal.span ({(p : 𝓞 K)} : Set (𝓞 K)) = P ^ p)
    (a : ℤ) (h : (a : 𝓞 K) ∈ P) :
    (p : ℤ) ∣ a := by
  have hp : p.Prime := Fact.out
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hpow : P ^ p ≤ P := by
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne_zero
    rw [hm, pow_succ]
    exact Ideal.mul_le.mpr (fun x _ y hy => P.mul_mem_left x hy)
  have hpP : (p : 𝓞 K) ∈ P := by
    apply hpow
    rw [← hP]
    exact Ideal.subset_span (Set.mem_singleton _)
  let Q : Ideal ℤ := P.under ℤ
  let J : Ideal ℤ := Ideal.span ({(p : ℤ)} : Set ℤ)
  have hQprime : Q.IsPrime := by
    change (Ideal.comap (algebraMap ℤ (𝓞 K)) P).IsPrime
    infer_instance
  have hJprime : J.IsPrime := by
    exact (Ideal.span_singleton_prime hpZ.ne_zero).mpr hpZ
  have hJ0 : J ≠ ⊥ := by
    simpa [J, Ideal.span_singleton_eq_bot] using hpZ.ne_zero
  have hJmax : J.IsMaximal := hJprime.isMaximal hJ0
  have hpQ : (p : ℤ) ∈ Q := by
    change algebraMap ℤ (𝓞 K) (p : ℤ) ∈ P
    simpa using hpP
  have hJQ : J ≤ Q := by
    change Ideal.span ({(p : ℤ)} : Set ℤ) ≤ Q
    exact Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hpQ)
  have heq : J = Q := hJmax.eq_of_le hQprime.ne_top hJQ
  have haQ : a ∈ Q := by
    change algebraMap ℤ (𝓞 K) a ∈ P
    simpa using h
  have haJ : a ∈ J := heq.symm ▸ haQ
  exact Ideal.mem_span_singleton.mp haJ

set_option maxHeartbeats 1700000 in
lemma int_in_high
    (hP : Ideal.span ({(p : 𝓞 K)} : Set (𝓞 K)) = P ^ p)
    (a : ℤ) (h : (a : 𝓞 K) ∈ P ^ (p + 1)) :
    ((p ^ 2 : ℕ) : ℤ) ∣ a := by
  have hle : P ^ (p + 1) ≤ P := by
    rw [pow_succ]
    exact Ideal.mul_le.mpr (fun x _ y hy => P.mul_mem_left x hy)
  have ha : (p : ℤ) ∣ a := int_in_prime K p P hP a (hle h)
  obtain ⟨b, hb⟩ := ha
  have hmul : (p : 𝓞 K) * (b : 𝓞 K) ∈ P ^ (p + 1) := by
    rw [hb, Int.cast_mul, Int.cast_natCast] at h
    exact h
  have hbP : (b : 𝓞 K) ∈ P := by
    simpa only [pow_one] using cancel_p K p P hP (b : 𝓞 K) 1 hmul
  obtain ⟨c, hc⟩ := int_in_prime K p P hP b hbP
  refine ⟨c, ?_⟩
  rw [hb, hc, Nat.cast_pow, pow_two, mul_assoc]

lemma small_uniformizer (P : Ideal (𝓞 K)) [P.IsMaximal] :
    ∃ x ∈ P, x ∉ P ^ 2 := by
  have hP0 : P ≠ ⊥ :=
    Ring.ne_bot_of_isMaximal_of_not_isField inferInstance
      (RingOfIntegers.not_isField K)
  have hP1 : P ≠ ⊤ := (inferInstance : P.IsMaximal).ne_top
  have hlt : P ^ 2 < P := P.pow_lt_self hP0 hP1 2 le_rfl
  by_contra! hall
  exact (not_le_of_gt hlt) (fun x hx => hall x hx)

end NumberFieldText.Ch9
