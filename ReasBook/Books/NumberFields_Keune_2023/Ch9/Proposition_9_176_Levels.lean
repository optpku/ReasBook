/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import Mathlib.Tactic
public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.Nat.Factorization.Basic

@[expose] public noncomputable section
namespace NFCDF
open Finset
variable {p m e i n : ℕ}

lemma level_mul (h : n = p ^ e * m) (hi : i ≤ e) : (p ^ i * m) * p ^ (e - i) = n := by
  rw [mul_right_comm,← pow_add,Nat.add_sub_of_le hi,h]

set_option maxHeartbeats 1100000 in
lemma level_pow (hp : p.Prime) (hc : p.Coprime m) (hm : m ≠ 0)
    {c : ℕ} (hd : c ∣ p ^ e * m) (i : ℕ) : c ∣ p ^ i * m ↔ c.factorization p ≤ i := by
  have hz : c ≠ 0 := ne_zero_of_dvd_ne_zero (mul_ne_zero (pow_ne_zero e hp.ne_zero) hm) hd
  have ht : ¬ p ∣ m := hp.coprime_iff_not_dvd.mp hc
  constructor
  · intro h
    have he := (Nat.factorization_le_iff_dvd hz (mul_ne_zero (pow_ne_zero i hp.ne_zero) hm)).mpr h p
    simpa [Nat.factorization_mul (pow_ne_zero i hp.ne_zero) hm,Nat.factorization_pow_self hp,hp.factorization_self,
      Nat.factorization_eq_zero_of_not_dvd ht] using he
  · intro h
    have hq := Nat.ordCompl_dvd_ordCompl_of_dvd hd p
    rw [Nat.ordCompl_pow_mul_of_not_dvd e hp ht] at hq
    conv_lhs => rw [← Nat.ordProj_mul_ordCompl_eq_self c p]
    exact mul_dvd_mul (pow_dvd_pow p h) hq

set_option maxHeartbeats 1100000 in
lemma exponent_layers (hp : p.Prime) (hc : p.Coprime m) (hm : m ≠ 0)
    {c : ℕ} (hd : c ∣ p ^ e * m) :
    c.factorization p = ∑ i ∈ range e, if c ∣ p^i*m then 0 else 1 := by
  have h := (level_pow hp hc hm hd e).mp hd
  have hi (i : ℕ) : (if c ∣ p^i*m then 0 else 1 : ℕ) = if i < c.factorization p then 1 else 0 := by
    have he := level_pow hp hc hm hd i
    by_cases hi : c.factorization p ≤ i
    · rw [if_pos (he.mpr hi),if_neg (not_lt.mpr hi)]
    · rw [if_neg (mt he.mp hi),if_pos (lt_of_not_ge hi)]
  simp_rw [hi]
  rw [← sum_filter,show (range e).filter (· < c.factorization p) =
    range (c.factorization p) by ext;simp;omega]
  simp

lemma sum_phi (hp : p.Prime) (hc : p.Coprime m) (j : ℕ) :
    ∑ i ∈ range (j+1), (p^i*m).totient = p^j*m.totient := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [sum_range_succ,ih,Nat.totient_mul (hc.pow_left _),Nat.totient_prime_pow_succ hp,
      pow_succ]
    have h : p = (p-1)+1 := by have := hp.pos;omega
    conv_rhs => lhs;rhs;rw [h]
    ring

lemma value_layers (hp : p.Prime) (hc : p.Coprime m) {b : ℕ} (hb : 0 < b) (hle : b ≤ e) :
    ∑ i ∈ range e, (if p^b ∣ p^(e-i) then (p^i*m).totient else 0) =
      p^(e-b)*m.totient := by
  simp only [Nat.pow_dvd_pow_iff_le_right hp.one_lt]
  rw [← sum_filter,show (range e).filter (fun i => b ≤ e-i) = range (e-b+1) by
    ext;simp;omega,sum_phi hp hc]

lemma totient_ratio (hp : p.Prime) (hc : p.Coprime m) {b : ℕ} (hb : 0 < b) (hle : b ≤ e) :
    (p^b).totient * (p^(e-b)*m.totient) = (p^e*m).totient := by
  rw [Nat.totient_mul (hc.pow_left _),Nat.totient_prime_pow hp hb,
    Nat.totient_prime_pow hp (by omega : 0 < e),← mul_assoc,mul_right_comm _ (p-1),
    ← pow_add,show b-1+(e-b)=e-1 by omega]
end NFCDF
