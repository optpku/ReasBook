/-
Authors: Yankun Wang
-/

module

public import Mathlib.NumberTheory.PrimesCongruentOne

/-!
# Theorem 2.10.6: infinitely many primes `≡ 3 (mod 4)`

The source (§2.8.4, "Square roots of `-1` modulo `p`") states, for completeness alongside
Theorem 2.35 (infinitely many primes `p ≡ 1 (mod 4)`), that there are also infinitely many primes
`p ≡ 3 (mod 4)`. The source proves it by contradiction: if `p₁, …, p_k` were all such primes, then
`N = 4·(∏ pᵢ) - 1 ≡ 3 (mod 4)` must have a prime divisor `p ≡ 3 (mod 4)`, which cannot be among the
`pᵢ`. Only the infinitude conclusion is asserted here; the proof is out of scope for the statement
stage.

The congruence is written with mathlib's `a ≡ b [MOD n]` notation (`Nat.ModEq`), matching the
sibling item `Ch2/Remark_2_10_4.lean`. The main owner mirrors the verified mod-`1` family in
`Mathlib.NumberTheory.PrimesCongruentOne` (`Nat.infinite_setOf_prime_modEq_one`).
-/

public section

open Nat

open scoped Nat

/-- Theorem 2.10.6: there are infinitely many primes `p ≡ 3 (mod 4)`, i.e. infinitely many primes
`p` with `p % 4 = 3`. The sibling mod-`1` analogue is `Nat.infinite_setOf_prime_modEq_one`
specialized to `k = 4`. -/
theorem infinite_setOf_prime_modEq_three_mod_four :
    Set.Infinite {p : ℕ | Nat.Prime p ∧ p ≡ 3 [MOD 4]} :=
  by
    apply Set.infinite_of_forall_exists_gt
    have aux : ∀ n : ℕ, n % 4 = 3 → ∃ p : ℕ, Nat.Prime p ∧ p % 4 = 3 ∧ p ∣ n := by
      intro n
      induction n using Nat.strong_induction_on with
      | h n ih =>
        intro hn
        obtain ⟨p, hp, hpn⟩ := Nat.exists_prime_and_dvd (show n ≠ 1 by omega)
        by_cases hp3 : p % 4 = 3
        · exact ⟨p, hp, hp3, hpn⟩
        · obtain ⟨k, hk⟩ := hpn
          have he : p % 4 * (k % 4) % 4 = 3 := by
            rw [← Nat.mul_mod, ← hk]
            exact hn
          have hp1 : p % 4 = 1 := by
            have hp4 := Nat.mod_lt p (by decide : 0 < 4)
            have hk4 := Nat.mod_lt k (by decide : 0 < 4)
            rcases (show p % 4 = 0 ∨ p % 4 = 1 ∨ p % 4 = 2 by omega) with hp0 | hp1 | hp2
            · simp [hp0] at he
            · exact hp1
            · rw [hp2] at he
              omega
          have hk3 : k % 4 = 3 := by simpa [hp1, Nat.mod_mod] using he
          have hkl : k < n := by
            rw [hk]
            have hpk := Nat.mul_le_mul_right k hp.two_le
            omega
          obtain ⟨q, hq, hq3, hqk⟩ := ih k hkl hk3
          exact ⟨q, hq, hq3, dvd_trans hqk (hk ▸ dvd_mul_left k p)⟩
    intro n
    let N := 4 * (n + 1).factorial - 1
    have hnF := Nat.factorial_pos (n + 1)
    have hN : N % 4 = 3 := by
      dsimp [N]
      omega
    obtain ⟨p, hp, hp3, hpd⟩ := aux N hN
    refine ⟨p, ⟨hp, hp3⟩, ?_⟩
    by_contra! h
    have hh : p ∣ 4 * (n + 1).factorial :=
      dvd_mul_of_dvd_right (Nat.dvd_factorial hp.pos (by omega)) _
    have hsum : N + 1 = 4 * (n + 1).factorial := by
      dsimp [N]
      omega
    have h1 : p ∣ 1 := by exact (Nat.dvd_add_iff_right hpd).mpr (hsum.symm ▸ hh)
    exact hp.ne_one (Nat.dvd_one.mp h1)
