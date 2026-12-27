/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch4.Corollary_4_123_FundamentalUnit
public import NumberFields_Keune_2023.Ch4.Definition_4_101_Conjugate
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Squarefree.Basic
public import Mathlib.Data.Nat.PrimeFin
public import Mathlib.NumberTheory.SumTwoSquares

/-! # Theorem 4.75 · Keune, *Number Fields* -/

@[expose] public section

noncomputable section

namespace RealQuadratic

private lemma products_of_primeFactors {m : ℕ} (hsf : Squarefree m)
    (h : ∀ p ∈ m.primeFactors, p = 2 ∨ p % 4 = 1) :
    (∃ s : Finset ℕ, (∀ p ∈ s, p.Prime ∧ p % 4 = 1) ∧ m = ∏ p ∈ s, p) ∨
      (∃ s : Finset ℕ, (∀ p ∈ s, p.Prime ∧ p % 4 = 1) ∧ m = 2 * ∏ p ∈ s, p) := by
  have hprod := Nat.prod_primeFactors_of_squarefree hsf
  by_cases h₂ : 2 ∈ m.primeFactors
  · right
    refine ⟨m.primeFactors.erase 2, ?_, ?_⟩
    · intro p hp
      obtain ⟨hne,hp⟩ := Finset.mem_erase.mp hp
      exact ⟨Nat.prime_of_mem_primeFactors hp, (h p hp).resolve_left hne⟩
    · exact hprod.symm.trans (Finset.mul_prod_erase _ _ h₂).symm
  · left
    refine ⟨m.primeFactors, ?_, hprod.symm⟩
    intro p hp
    exact ⟨Nat.prime_of_mem_primeFactors hp, (h p hp).resolve_left (fun he ↦ h₂ (he ▸ hp))⟩

/-- The norm branch of the integral representation of a fundamental unit is determined by
its actual conjugate. The positive Pell equation would make the unit rational. -/
private lemma pell_neg_of_norm {m : ℕ} {ε : ℝ}
    (hm : 1 < m) (hε : IsFundamentalUnit m ε) (hn : ε * conj ε = -1) :
    ∃ x y : ℤ, x^2 - fieldDisc m * y^2 = -4 := by
  obtain ⟨x,y,h,heq|heq⟩ := hε.isOrderUnit
  · exfalso
    have hD : 0 ≤ (fieldDisc m : ℝ) := by
      unfold fieldDisc; split <;> positivity
    have hsqrt := Real.sq_sqrt hD
    have heq' : (x : ℝ)^2 - (fieldDisc m : ℝ) * (y : ℝ)^2 = 4 := by exact_mod_cast heq
    have pell : ε^2 - (x : ℝ)*ε + 1 = 0 := by
      rw [h]
      nlinarith only [heq', congrArg (· * (y : ℝ)^2) hsqrt]
    let c : ℚ := (minpoly ℚ ε).coeff 1
    change ε * (-(c : ℝ) - ε) = -1 at hn
    have hx : ε * ((x : ℝ) + c) = 2 := by nlinarith only [pell, hn]
    have hne : (x : ℝ) + c ≠ 0 := by intro hzero; rw [hzero, mul_zero] at hx; norm_num at hx
    let q : ℚ := 2 / (x + c)
    have hq : ε = (q : ℝ) := by
      dsimp [q]; push_cast; exact (eq_div_iff hne).mpr hx
    have hc : c = 1 := by
      dsimp [c]; rw [hq]
      change (minpoly ℚ (algebraMap ℚ ℝ q)).coeff 1 = 1
      rw [minpoly.eq_X_sub_C]; simp
    rw [hc] at hn; norm_num at hn
    nlinarith [hε.one_lt, sq_nonneg ε]
  · exact ⟨x,y,heq⟩

private lemma factors_of_norm {m : ℕ} {ε : ℝ}
    (hm : 1 < m) (hε : IsFundamentalUnit m ε) (hn : ε * conj ε = -1) :
    ∀ p ∈ m.primeFactors, p = 2 ∨ p % 4 = 1 := by
  obtain ⟨x,y,h⟩ := pell_neg_of_norm hm hε hn
  intro p hp
  have hprime := Nat.prime_of_mem_primeFactors hp
  rcases hprime.eq_two_or_odd with h₂ | hodd
  · exact Or.inl h₂
  right
  haveI : Fact p.Prime := ⟨hprime⟩
  have hpm : (p : ℤ) ∣ (m : ℤ) := by exact_mod_cast Nat.dvd_of_mem_primeFactors hp
  have hD : (p : ℤ) ∣ fieldDisc m := by unfold fieldDisc; split <;> simp_all [dvd_mul_of_dvd_right]
  have hd0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hD
  have hr := congrArg (Int.castRingHom (ZMod p)) h
  simp only [map_sub, map_pow, map_mul, Int.coe_castRingHom, hd0, zero_mul, sub_zero] at hr
  have h₂ : (2 : ZMod p) ≠ 0 := by
    intro he
    have hp2 : p ∣ (2 : ℕ) := (ZMod.natCast_eq_zero_iff _ _).mp (by simpa using he)
    rcases (Nat.dvd_prime Nat.prime_two).mp hp2 with hp1 | hp2
    · exact hprime.ne_one hp1
    · omega
  have hneg : (x : ZMod p)^2 = -(2 : ZMod p)^2 := by norm_num at hr ⊢; exact hr
  have := ZMod.mod_four_ne_three_of_sq_eq_neg_sq' h₂ hneg
  omega

theorem eq_prod_primes_mod_four_or_two_mul_of_fundamentalUnit_norm_neg_one (m : ℕ) (hm : 1 < m)
    (hsf : Squarefree m) (ε : ℝ) (hε : IsFundamentalUnit m ε) (h_norm : ε * conj ε = -1) :
    (∃ s : Finset ℕ, (∀ p ∈ s, p.Prime ∧ p % 4 = 1) ∧ m = ∏ p ∈ s, p) ∨
      (∃ s : Finset ℕ, (∀ p ∈ s, p.Prime ∧ p % 4 = 1) ∧ m = 2 * ∏ p ∈ s, p) :=
  products_of_primeFactors hsf (factors_of_norm hm hε h_norm)

theorem eq_prod_primes_mod_four_or_two_mul_of_sq_add_sq (m : ℕ) (hsf : Squarefree m)
    (h : ∃ x y : ℕ, m = x ^ 2 + y ^ 2) :
    (∃ s : Finset ℕ, (∀ p ∈ s, p.Prime ∧ p % 4 = 1) ∧ m = ∏ p ∈ s, p) ∨
      (∃ s : Finset ℕ, (∀ p ∈ s, p.Prime ∧ p % 4 = 1) ∧ m = 2 * ∏ p ∈ s, p)  := by
  apply products_of_primeFactors hsf
  intro p hp
  have hprime := Nat.prime_of_mem_primeFactors hp
  rcases hprime.eq_two_or_odd with h₂ | hodd
  · exact Or.inl h₂
  right
  have he := Nat.eq_sq_add_sq_iff.mp h p hp
  have hval := Nat.factorization_eq_one_of_squarefree hsf hprime (Nat.dvd_of_mem_primeFactors hp)
  rw [Nat.factorization_def _ hprime] at hval
  by_contra h1
  have hp3 : p % 4 = 3 := by omega
  have := he hp3
  rw [hval] at this
  exact Nat.not_even_one this

theorem forall_primeFactors_eq_two_or_mod_four_eq_one_of_norm_neg_one (m : ℕ) (hm : 1 < m)
    (hsf : Squarefree m) (ε : ℝ) (hε : IsFundamentalUnit m ε) (h_norm : ε * conj ε = -1) :
    ∀ p ∈ m.primeFactors, p = 2 ∨ p % 4 = 1 := factors_of_norm hm hε h_norm

end RealQuadratic
