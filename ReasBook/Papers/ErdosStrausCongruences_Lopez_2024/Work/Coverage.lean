/-
Authors: Yankun Wang
-/

import ErdosStrausCongruences_Lopez_2024.Work.Extensions
import Mathlib.Data.Nat.Prime.Basic

namespace ESExperiment

/-- Reduction to prime inputs, using genuine scaling witnesses. -/
theorem prime_solution_coverage_implies_ES
    (hprime : ∀ p : ℕ, p.Prime → HasES p) :
    ∀ n : ℕ, 2 ≤ n → HasES n := by
  intro n hn
  obtain ⟨p, hp, hpn⟩ := Nat.exists_prime_and_dvd (show n ≠ 1 by omega)
  obtain ⟨m, hm⟩ := hpn
  have hmp : 0 < m := by
    by_contra h
    have hm0 : m = 0 := by omega
    simp [hm0] at hm
    omega
  have hs := hasES_scale hmp (hprime p hp)
  have he : m*p = n := by simpa [Nat.mul_comm] using hm.symm
  rw [he] at hs
  exact hs

/-- The proven logical implication in Conjecture 1; the coverage premise
itself is deliberately left as a premise, not introduced as an axiom. -/
theorem AB_prime_coverage_implies_ES
    (hcoverage : ∀ p : ℕ, p.Prime → p % 4 = 1 → HasTypeA p ∨ TypeB p) :
    ∀ n : ℕ, 2 ≤ n → HasES n := by
  apply prime_solution_coverage_implies_ES
  intro p hp
  rcases hp.eq_two_or_odd with htwo | hodd
  · subst p
    exact even_hasES 1 (by decide)
  · have hres : p % 4 = 1 ∨ p % 4 = 3 := by omega
    rcases hres with hres | hres
    · rcases hcoverage p hp hres with hA | hB
      · exact hasTypeA_hasES hp.pos hA
      · exact typeB_hasES hp.pos hB
    · have he : p = 4*(p/4)+3 := by omega
      rw [he]
      exact fourKAddThree_hasES (p/4)

/-- A reusable form for the analogous A/B/C implication: only a verified
bridge from the third alternative to an actual ES solution is required. -/
theorem ABC_prime_coverage_implies_ES (C : ℕ → Prop)
    (hC : ∀ p : ℕ, 0 < p → C p → HasES p)
    (hcoverage : ∀ p : ℕ, p.Prime → p % 4 = 1 → HasTypeA p ∨ TypeB p ∨ C p) :
    ∀ n : ℕ, 2 ≤ n → HasES n := by
  apply prime_solution_coverage_implies_ES
  intro p hp
  rcases hp.eq_two_or_odd with htwo | hodd
  · subst p
    exact even_hasES 1 (by decide)
  · have hres : p % 4 = 1 ∨ p % 4 = 3 := by omega
    rcases hres with hres | hres
    · rcases hcoverage p hp hres with hA | hB | hthird
      · exact hasTypeA_hasES hp.pos hA
      · exact typeB_hasES hp.pos hB
      · exact hC p hp.pos hthird
    · have he : p = 4*(p/4)+3 := by omega
      rw [he]
      exact fourKAddThree_hasES (p/4)

end ESExperiment
