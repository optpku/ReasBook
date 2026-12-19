/-
Authors: Yankun Wang
-/

import ErdosStrausCongruences_Lopez_2024.Work.TypeBCore
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.GCD.Basic
import Lean.Elab.Tactic.Omega

/-!
The raw PDF asks that a and b individually divide k+1+t. In the prime
case, its sum condition forces those divisors to be coprime, so that the
product-divisibility normalization has exactly the same meaning.
The primality assumption is essential for this equivalence.
-/
namespace ESExperiment

def IndividualFactorCondition (k : ℕ) : Prop :=
  ∃ t a b : ℕ, 0 < a ∧ 0 < b ∧ a ∣ k+1+t ∧ b ∣ k+1+t ∧ a+b = 3+4*t

theorem individual_factors_coprime_prime {k t a b : ℕ}
    (hp : Nat.Prime (4 * k + 1)) (_ha : 0 < a) (_hb : 0 < b)
    (haN : a ∣ k + 1 + t) (hbN : b ∣ k + 1 + t) (hsum : a + b = 3 + 4 * t) :
    Nat.Coprime a b := by
  have hN : 0 < k+1+t := by omega
  have ha_bound : a ≤ k+1+t := Nat.le_of_dvd hN haN
  have hb_bound : b ≤ k+1+t := Nat.le_of_dvd hN hbN
  have hN_lt : k+1+t < 4*k+1 := by omega
  let g := Nat.gcd a b
  have hgN : g ∣ k+1+t := dvd_trans (Nat.gcd_dvd_left a b) haN
  have hgsum : g ∣ a+b := Nat.dvd_add (Nat.gcd_dvd_left a b) (Nat.gcd_dvd_right a b)
  have hg4N : g ∣ 4*(k+1+t) := dvd_mul_of_dvd_right hgN 4
  have hgp : g ∣ 4*k+1 := by
    have hsub := Nat.dvd_sub hg4N hgsum
    have heq : 4*(k+1+t)-(a+b) = 4*k+1 := by omega
    simpa only [heq] using hsub
  have hg_lt : g < 4*k+1 := (Nat.le_of_dvd hN hgN).trans_lt hN_lt
  change g = 1
  rcases hp.eq_one_or_self_of_dvd g hgp with hone | hself
  · exact hone
  · omega

theorem individual_factors_product_dvd_prime {k t a b : ℕ}
    (hp : Nat.Prime (4 * k + 1)) (ha : 0 < a) (hb : 0 < b)
    (haN : a ∣ k + 1 + t) (hbN : b ∣ k + 1 + t) (hsum : a + b = 3 + 4 * t) :
    a*b ∣ k+1+t :=
  (individual_factors_coprime_prime hp ha hb haN hbN hsum).mul_dvd_of_dvd_of_dvd haN hbN

theorem factorCondition_iff_individual_prime (k : ℕ) (hp : Nat.Prime (4 * k + 1)) :
    FactorCondition k ↔ IndividualFactorCondition k := by
  constructor
  · rintro ⟨t,a,b,ha,hb,hab,hsum⟩
    exact ⟨t,a,b,ha,hb,dvd_trans (Nat.dvd_mul_right a b) hab,
      dvd_trans (Nat.dvd_mul_left b a) hab,hsum⟩
  · rintro ⟨t,a,b,ha,hb,haN,hbN,hsum⟩
    exact ⟨t,a,b,ha,hb,individual_factors_product_dvd_prime hp ha hb haN hbN hsum,hsum⟩

end ESExperiment
