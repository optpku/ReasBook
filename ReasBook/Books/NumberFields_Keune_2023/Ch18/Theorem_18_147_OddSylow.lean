/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch18.Theorem_18_147_Central
public import Mathlib.Data.Nat.Choose.Dvd

@[expose] public noncomputable section
open scoped Pointwise ArithmeticFunction.Moebius commutatorElement
open Subgroup
namespace NumberField.PrimePairs
universe u
set_option backward.isDefEq.respectTransparency false
variable {G : Type u} [Group G] [Fintype G] {p q : ℕ}

set_option maxHeartbeats 580000 in
/-- Collection of powers when commutators are central and the p-th powers are central. -/
lemma power_hom_aux (hp : p.Prime) (hp2 : 2 < p)
    (hc : ∀ x y : G, ⁅x,y⁆ ∈ center G) (hz : ∀ x : G, x^p ∈ center G)
    (x y : G) : (x*y)^p = x^p*y^p := by
  let c := ⁅y,x⁆
  have hcom (a : G) : Commute a c := mem_center_iff.mp (hc y x) a
  have he : y*x = c*(x*y) := by simp [c,commutatorElement_def,mul_assoc]
  have hmove (n : ℕ) : y^n*x = c^n*(x*y^n) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ',mul_assoc,ih,← mul_assoc,((hcom y).pow_right n).eq,mul_assoc,
        ← mul_assoc y x,he,mul_assoc c, mul_assoc x,pow_succ c,mul_assoc]
  have hcp : c^p = 1 := by
    apply mul_right_cancel (b:=x*y^p)
    rw [one_mul,← hmove,mem_center_iff.mp (hz y) x]
  have hpow (n : ℕ) : (x*y)^n = c^(n.choose 2)*(x^n*y^n) := by
    induction n with
    | zero => simp
    | succ n ih =>
      have e : n.succ.choose 2 = n.choose 2 + n := by
        rw [Nat.choose_succ_succ,Nat.choose_one_right,add_comm]
      rw [pow_succ,ih,e,pow_add,pow_succ x,pow_succ y,mul_assoc,mul_assoc,
        ← mul_assoc (y^n),hmove,mul_assoc (c^n),← mul_assoc (x^n),
        ((hcom (x^n)).pow_right n).eq]
      simp only [mul_assoc]
  rw [hpow,orderOf_dvd_iff_pow_eq_one.mp (dvd_trans
    (orderOf_dvd_iff_pow_eq_one.mpr hcp) (hp.dvd_choose_self (by decide) hp2)),one_mul]

set_option maxHeartbeats 580000 in
lemma covered_by_index_prime (hp : p.Prime) {n : ℕ} (hcard : Nat.card G = p ^ (n + 1))
    (hg : ¬ IsCyclic G) (x : G) : ∃ H : Subgroup G, Nat.card H = p^n ∧ x ∈ H := by
  letI : Fact p.Prime := ⟨hp⟩
  have hP : IsPGroup p G := IsPGroup.iff_card.mpr ⟨_,hcard⟩
  obtain ⟨m,hm⟩ := (hP.to_subgroup (zpowers x)).exists_card_eq
  have hlt : Nat.card (zpowers x) < Nat.card G := by
    apply lt_of_le_of_ne (zpowers x).card_le_card_group
    exact fun he => hg (isCyclic_of_orderOf_eq_card x ((Nat.card_zpowers x).symm.trans he))
  rw [hm,hcard,pow_lt_pow_iff_right₀ hp.one_lt] at hlt
  obtain ⟨H,hH,hx⟩ := Sylow.exists_subgroup_card_pow_prime_le p
    (m:=n) (by rw [hcard,pow_succ];exact dvd_mul_right _ _) (zpowers x) hm (by omega)
  exact ⟨H,hH,hx (mem_zpowers x)⟩

set_option maxHeartbeats 580000 in
lemma index_prime_mem (hp : p.Prime) {n : ℕ} (hcard : Nat.card G = p ^ (n + 1))
    (H : Subgroup G) (hH : Nat.card H = p ^ n) (x y : G) : x ^ p ∈ H ∧ ⁅x, y⁆ ∈ H := by
  letI : Fact p.Prime := ⟨hp⟩
  have hi : H.index = p := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.card_pos (α:=H))
    rw [H.card_mul_index,hcard,pow_succ,hH]
  have hf : (Nat.card G).minFac = p := by
    rw [hcard]
    have hr := Nat.minFac_prime (Nat.one_lt_pow (by omega : n+1 ≠ 0) hp.one_lt).ne'
    exact (Nat.prime_dvd_prime_iff_eq hr hp).mp (hr.dvd_of_dvd_pow (Nat.minFac_dvd _))
  letI := normal_of_index_eq_minFac_card (hi.trans hf.symm)
  have he : Nat.card (G ⧸ H) = p := H.index_eq_card.symm.trans hi
  letI := isCyclic_of_prime_card he
  constructor
  · apply (QuotientGroup.eq_one_iff (N:=H) _).mp
    change QuotientGroup.mk' H (x ^ p) = _
    rw [map_pow,← he]
    exact pow_card_eq_one'
  · apply (QuotientGroup.eq_one_iff (N:=H) _).mp
    change QuotientGroup.mk' H ⁅x,y⁆ = _
    rw [map_commutatorElement, commutatorElement_eq_one_iff_mul_comm]
    exact mul_comm' _ _

set_option maxHeartbeats 580000 in
open scoped Classical in
lemma power_ker_le (h : Good G) (hp : p.Prime) (hP : IsPGroup p G)
    [Nontrivial G] (f : G →* G) (hf : ∀ x, f x = x ^ p) : Nat.card f.ker ≤ p := by
  letI : Fact p.Prime := ⟨hp⟩
  letI := hP.center_nontrivial
  obtain ⟨a,ha⟩ := exists_ne (1 : center G)
  obtain ⟨q,k,hq,hb⟩ := prime_power_of_ne (show (a : G) ≠ 1 from fun e => ha (Subtype.ext e))
  obtain ⟨n,hn⟩ := hP.exists_card_eq
  have hqp : q = p := by
    apply (Nat.prime_dvd_prime_iff_eq hq hp).mp
    apply hq.dvd_of_dvd_pow (n:=n)
    rw [← hn,← hb]
    exact orderOf_dvd_natCard _
  let A := zpowers ((a:G)^k)
  have hA : Nat.card A = p := (Nat.card_zpowers _).trans (hb.trans hqp)
  have hu := unique_of_center h hp A hA (zpowers_le.mpr ((center G).pow_mem a.2 _))
  have hl : f.ker ≤ A := by
    intro z hz
    by_cases he : z = 1
    · exact he.symm ▸ A.one_mem
    have ho := orderOf_eq_prime (p:=p) ((hf z).symm.trans (MonoidHom.mem_ker.mp hz)) he
    rw [← hu (zpowers z) ((Nat.card_zpowers _).trans ho)]
    exact mem_zpowers z
  exact (card_le_of_le hl).trans hA.le

set_option maxHeartbeats 580000 in
open scoped Classical in
/-- In an odd p-group, the prime-pair hypothesis forces cyclicity. -/
lemma good_odd_power (hp : p.Prime) (hp2 : 2 < p) (n : ℕ)
    (h : Good G) (hcard : Nat.card G = p ^ n) : IsCyclic G := by
  induction n generalizing G with
  | zero =>
    rw [pow_zero] at hcard
    letI := (Nat.card_eq_one_iff_unique.mp hcard).1
    exact isCyclic_of_subsingleton
  | succ n ih =>
    by_contra hg
    have hP : IsPGroup p G := by
      letI : Fact p.Prime := ⟨hp⟩
      exact IsPGroup.iff_card.mpr ⟨_,hcard⟩
    letI : Nontrivial G := not_subsingleton_iff_nontrivial.mp fun hs => hg isCyclic_of_subsingleton
    have hcov := covered_by_index_prime hp hcard hg
    have hcen (a : G) (ha : ∀ H : Subgroup G, Nat.card H = p^n → a ∈ H) : a ∈ center G := by
      apply mem_center_iff.mpr
      intro z
      obtain ⟨H,hH,hz⟩ := hcov z
      letI := ih (h.sub H) hH
      exact (commute_in hz (ha H hH)).eq
    have hcomm (x y : G) : ⁅x,y⁆ ∈ center G :=
      hcen _ fun H hH => (index_prime_mem hp hcard H hH x y).2
    have hpow (x : G) : x^p ∈ center G :=
      hcen _ fun H hH => (index_prime_mem hp hcard H hH x x).1
    let f : G →* G := {
      toFun := fun x => x^p
      map_one' := one_pow _
      map_mul' := power_hom_aux hp hp2 hcomm hpow }
    have hker := power_ker_le h hp hP f (fun _ => rfl)
    have hsize : p^n ≤ Nat.card f.range := by
      apply le_of_mul_le_mul_left _ hp.pos
      calc
        p * p^n = Nat.card G := by rw [hcard,pow_succ']
        _ = Nat.card f.ker * Nat.card f.range := by rw [← index_ker,card_mul_index]
        _ ≤ _ := Nat.mul_le_mul_right _ hker
    have he (H : Subgroup G) (hH : Nat.card H = p^n) : f.range = H := by
      apply eq_of_le_of_card_ge _ (hH.le.trans hsize)
      rintro _ ⟨x,rfl⟩
      exact (index_prime_mem hp hcard H hH x x).1
    have hall : f.range = ⊤ := by
      apply top_unique
      intro x _
      obtain ⟨H,hH,hx⟩ := hcov x
      rwa [he H hH]
    obtain ⟨H,hH,_⟩ := hcov 1
    rw [← he H hH,hall,card_top,hcard] at hH
    exact (pow_lt_pow_right₀ hp.one_lt (Nat.lt_succ_self n)).ne hH.symm

set_option maxHeartbeats 580000 in
open scoped Classical in
lemma good_zgroup (h : Good G) (ho : ¬ 2 ∣ Nat.card G) : IsZGroup G := by
  constructor
  intro p hp P
  letI : Fact p.Prime := ⟨hp⟩
  by_cases h2 : 2 < p
  · exact good_odd_power hp h2 _ (h.sub P.toSubgroup) P.card_eq_multiplicity
  have he : p = 2 := le_antisymm (le_of_not_gt h2) hp.two_le
  have hv := P.card_eq_multiplicity
  have hn : ¬ p ∣ Nat.card G := he.symm ▸ ho
  rw [Nat.factorization_eq_zero_of_not_dvd hn,pow_zero] at hv
  letI := (Nat.card_eq_one_iff_unique.mp hv).1
  exact isCyclic_of_subsingleton

end NumberField.PrimePairs
