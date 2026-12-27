/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import Mathlib.RingTheory.ZMod.UnitsCyclic
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Expand
public import Mathlib.Data.Nat.MaxPowDiv
public import Mathlib.Data.Nat.Prime.Infinite

/-! # Lemma 14.14 · Keune, *Number Fields* -/

@[expose] public section

noncomputable section

namespace ZMod

private theorem exists_prime_gt_dvd_orderOf (a n B : ℕ) (ha : 2 ≤ a) (hn : 0 < n) :
    ∃ l : ℕ, l.Prime ∧ B < l ∧ a.Coprime l ∧ n ∣ orderOf (a : ZMod l) := by
  obtain ⟨r, hbound, hr⟩ := Nat.exists_infinite_primes (max B n + 1)
  have hrn : n < r := lt_of_lt_of_le (Nat.lt_succ_of_le (le_max_right B n)) hbound
  have hrB : B < r := lt_of_lt_of_le (Nat.lt_succ_of_le (le_max_left B n)) hbound
  let N := r * n
  have hN : 1 < N := by
    exact hr.one_lt.trans_le (Nat.le_mul_of_pos_right _ hn)
  let c := (Polynomial.cyclotomic N ℤ).eval (a : ℤ)
  have hlarge : 1 < c.natAbs := by
    have hc := Polynomial.sub_one_lt_natAbs_cyclotomic_eval (q := a) hN (by omega)
    exact lt_of_le_of_lt (by omega) hc
  obtain ⟨l, hl, hldvd⟩ := Nat.exists_prime_and_dvd (n := c.natAbs) (by omega)
  letI : Fact l.Prime := ⟨hl⟩
  have hroot : (Polynomial.cyclotomic N (ZMod l)).IsRoot (a : ZMod l) := by
    have hdvd : (l : ℤ) ∣ c := Int.natCast_dvd.mpr hldvd
    have hc0 : (c : ZMod l) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd c l).mpr hdvd
    rw [Polynomial.IsRoot.def]
    change (Int.castRingHom (ZMod l)) ((Polynomial.cyclotomic N ℤ).eval (a : ℤ)) = 0 at hc0
    rw [← Polynomial.cyclotomic.eval_apply] at hc0
    simpa only [Int.coe_castRingHom, Int.cast_natCast] using hc0
  have hcop : a.Coprime l := Polynomial.coprime_of_root_cyclotomic (zero_lt_one.trans hN) hroot
  let k := padicValNat l N
  let t := Nat.divMaxPow N l
  have hfactor : l ^ k * t = N := Nat.pow_padicValNat_mul_divMaxPow l N
  have hnotdiv : ¬ l ∣ t := Nat.not_dvd_divMaxPow hl.one_lt (by omega)
  letI : NeZero (t : ZMod l) := ⟨(ZMod.natCast_eq_zero_iff t l).not.mpr hnotdiv⟩
  have hprimitive : IsPrimitiveRoot (a : ZMod l) t := by
    apply (Polynomial.isRoot_cyclotomic_prime_pow_mul_iff_of_charP (p := l) (k := k)).mp
    rwa [hfactor]
  have horder : orderOf (a : ZMod l) = t := hprimitive.eq_orderOf.symm
  have htdvd : t ∣ l - 1 := by
    have h := orderOf_dvd_card (x := ZMod.unitOfCoprime a hcop)
    rwa [ZMod.card_units_eq_totient, Nat.totient_prime hl, ← orderOf_units,
      ZMod.coe_unitOfCoprime, horder] at h
  have hrl : r ≤ l := by
    by_contra! h
    have hrN : r ∣ l ^ k * t := by rw [hfactor]; exact dvd_mul_right r n
    have hrt : r ∣ t := by
      rcases hr.dvd_mul.mp hrN with hrpow | hrt
      · exact False.elim ((not_le_of_gt h) (Nat.le_of_dvd hl.pos (hr.dvd_of_dvd_pow hrpow)))
      · exact hrt
    have hrle : r ≤ l - 1 := Nat.le_of_dvd (by have := hl.two_le; omega) (hrt.trans htdvd)
    omega
  have hln : ¬ l ∣ n := fun h ↦ (not_le_of_gt (hrn.trans_le hrl)) (Nat.le_of_dvd hn h)
  have hdvd : n ∣ l ^ k * t := by rw [hfactor]; exact dvd_mul_left n r
  have hnt := ((hl.coprime_iff_not_dvd.mpr hln).pow_left k).symm.dvd_of_dvd_mul_left hdvd
  exact ⟨l, hl, hrB.trans_le hrl, hcop, horder.symm ▸ hnt⟩

theorem exists_pow_oddPrime_dvd_orderOf (a n : ℕ) (ha : 2 ≤ a) (hn : 0 < n) :
    Set.Infinite {l : ℕ | l.Prime ∧ Odd l ∧
      ∃ m : ℕ, 0 < m ∧ a.Coprime (l ^ m) ∧ n ∣ orderOf (a : ZMod (l ^ m))} := by
  apply Set.infinite_of_not_bddAbove
  rw [not_bddAbove_iff]
  intro B
  obtain ⟨l, hl, hmax, hcop, horder⟩ := exists_prime_gt_dvd_orderOf a n (max B 2) ha hn
  have h2 : 2 < l := lt_of_le_of_lt (le_max_right B 2) hmax
  have hpow : n ∣ orderOf (a : ZMod (l ^ 1)) :=
    Eq.mp (congrArg (fun k : ℕ => n ∣ orderOf (a : ZMod k)) (pow_one l).symm) horder
  exact ⟨l, ⟨hl, hl.odd_of_ne_two (by omega), 1, by decide, by simpa only [pow_one], hpow⟩,
    lt_of_le_of_lt (le_max_left B 2) hmax⟩

theorem exists_pow_prime_orderOf_dvd (a n : ℕ) (ha : 2 ≤ a) (hn : 0 < n) :
    ∃ l m : ℕ, l.Prime ∧ 2 < l ∧ 0 < m ∧ a.Coprime (l ^ m) ∧ n ∣ orderOf (a : ZMod (l ^ m)) := by
  obtain ⟨l, hl, h2, hcop, horder⟩ := exists_prime_gt_dvd_orderOf a n 2 ha hn
  have hpow : n ∣ orderOf (a : ZMod (l ^ 1)) :=
    Eq.mp (congrArg (fun k : ℕ => n ∣ orderOf (a : ZMod k)) (pow_one l).symm) horder
  exact ⟨l, 1, hl, h2, by decide, by simpa only [pow_one], hpow⟩

theorem unitOfCoprime_orderOf_dvd_of_cyclotomic_root {n a : ℕ} (hn : 0 < n) {l : ℕ} [Fact l.Prime]
    (hroot : (Polynomial.cyclotomic n (ZMod l)).IsRoot (a : ZMod l)) :
    orderOf (ZMod.unitOfCoprime a (Polynomial.coprime_of_root_cyclotomic hn hroot)) ∣ n :=
  Polynomial.orderOf_root_cyclotomic_dvd hn hroot

end ZMod
