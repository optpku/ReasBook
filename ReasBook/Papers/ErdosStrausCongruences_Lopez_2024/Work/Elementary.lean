/-
Authors: Yankun Wang
-/

import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.Ring.Parity
import Mathlib.Tactic.NormNum
import Lean.Elab.Tactic.Omega

/-!
Elementary number theory used in the Erdos--Straus paper.
All declarations in this module have actual proofs, without new axioms.
-/

namespace ESExperiment.Elementary

/-- The modulus-eight half of the source's elementary case analysis. -/
theorem square_mod_eight_of_odd (n : ℕ) (hodd : Odd n) :
    n ^ 2 ≡ 1 [MOD 8] := by
  have htwo : n % 2 = 1 := Nat.odd_iff.mp hodd
  have htwo8 : (n % 8) % 2 = 1 := by
    rw [Nat.mod_mod_of_dvd n (by decide : 2 ∣ 8)]
    exact htwo
  have hbound : n % 8 < 8 := Nat.mod_lt n (by decide)
  have hcases : n % 8 = 1 ∨ n % 8 = 3 ∨ n % 8 = 5 ∨ n % 8 = 7 := by omega
  rcases hcases with h | h | h | h <;> norm_num [Nat.ModEq, Nat.pow_mod, h]

/-- The modulus-three half of the source's elementary case analysis. -/
theorem square_mod_three_of_not_dvd (n : ℕ) (hthree : ¬ 3 ∣ n) :
    n ^ 2 ≡ 1 [MOD 3] := by
  have hthree' : n % 3 ≠ 0 := by
    intro h
    exact hthree (Nat.dvd_of_mod_eq_zero h)
  have hcases : n % 3 = 1 ∨ n % 3 = 2 := by omega
  rcases hcases with h | h <;> norm_num [Nat.ModEq, Nat.pow_mod, h]

/-- The paper's Theorem 3 (JSON Theorem 1.1.12), with the unnecessary
lower bound removed. The proof follows the paper: first prove the two
congruences modulo eight and three, then combine them by CRT. -/
theorem square_mod_twentyFour (n : ℕ) (hodd : Odd n) (hthree : ¬ 3 ∣ n) :
    n ^ 2 ≡ 1 [MOD 24] := by
  have h8 := square_mod_eight_of_odd n hodd
  have h3 := square_mod_three_of_not_dvd n hthree
  simpa using
    (Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime 8 3)).mp ⟨h8, h3⟩

/-- Exact source-facing form, retaining the paper's lower bound. -/
theorem square_mod_twentyFour_source (n : ℕ) (_hge : 5 ≤ n)
    (hodd : Odd n) (hthree : ¬ 3 ∣ n) : n ^ 2 ≡ 1 [MOD 24] :=
  square_mod_twentyFour n hodd hthree

/-- The prime specialization printed after the paper's Theorem 3. -/
theorem prime_square_mod_twentyFour {p : ℕ} (hp : Nat.Prime p) (hthree : 3 < p) :
    p ^ 2 ≡ 1 [MOD 24] := by
  apply square_mod_twentyFour
  · exact hp.odd_of_ne_two (by omega)
  · intro h
    have heq : 3 = p := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp h
    omega

/-- A product congruent to two modulo three has at least one factor with
that residue. This is the finite-residue step in the paper's prime-factor
observation (JSON Proposition 1.1.6). -/
theorem factor_two_mod_three_of_mul {a b : ℕ} (h : (a * b) % 3 = 2) :
    a % 3 = 2 ∨ b % 3 = 2 := by
  have ha : a % 3 = 0 ∨ a % 3 = 1 ∨ a % 3 = 2 := by omega
  have hb : b % 3 = 0 ∨ b % 3 = 1 ∨ b % 3 = 2 := by omega
  rw [Nat.mul_mod] at h
  rcases ha with ha | ha | ha <;> rcases hb with hb | hb | hb <;>
    simp_all

/-- Every natural number congruent to two modulo three has a prime divisor
congruent to two modulo three. -/
theorem exists_prime_factor_two_mod_three (N : ℕ) (hN : N % 3 = 2) :
    ∃ q : ℕ, Nat.Prime q ∧ q ∣ N ∧ q % 3 = 2 := by
  have aux : ∀ n : ℕ, n % 3 = 2 →
      ∃ q : ℕ, Nat.Prime q ∧ q ∣ n ∧ q % 3 = 2 := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro hn
      by_cases hp : Nat.Prime n
      · exact ⟨n, hp, dvd_refl n, hn⟩
      · have hge : 2 ≤ n := by omega
        obtain ⟨a, b, ha, hb, hab⟩ := (Nat.not_prime_iff_exists_mul_eq hge).mp hp
        have hm : (a * b) % 3 = 2 := by simpa [hab] using hn
        rcases factor_two_mod_three_of_mul hm with hares | hbres
        · obtain ⟨q, hq, hqa, hqres⟩ := ih a ha hares
          refine ⟨q, hq, ?_, hqres⟩
          rw [← hab]
          exact dvd_trans hqa (Nat.dvd_mul_right a b)
        · obtain ⟨q, hq, hqb, hqres⟩ := ih b hb hbres
          refine ⟨q, hq, ?_, hqres⟩
          rw [← hab]
          exact dvd_trans hqb (Nat.dvd_mul_left b a)
  exact aux N hN

/-- The source's divisor-to-prime-divisor observation: a divisor with
residue two modulo three yields a prime divisor with that residue. -/
theorem exists_prime_factor_of_divisor_two_mod_three {N w : ℕ}
    (hw : w ∣ N) (hwres : w ≡ 2 [MOD 3]) :
    ∃ q : ℕ, Nat.Prime q ∧ q ∣ N ∧ q ≡ 2 [MOD 3] := by
  have hwres' : w % 3 = 2 := by simpa [Nat.ModEq] using hwres
  obtain ⟨q, hq, hqw, hqres⟩ := exists_prime_factor_two_mod_three w hwres'
  refine ⟨q, hq, dvd_trans hqw hw, ?_⟩
  simpa [Nat.ModEq] using hqres

/-- For positive factors, their sum is bounded by their product plus one. -/
theorem positive_sum_le_product_add_one {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    a + b ≤ a * b + 1 := by
  cases a with
  | zero => omega
  | succ a =>
    cases b with
    | zero => omega
    | succ b =>
      simp only [Nat.succ_eq_add_one, Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
      omega

/-- JSON Proposition 1.1.42: the original proof bounds the sum of two
positive factors whose product divides `k+1+t`. No prime assumption is
needed for this arithmetic part. -/
theorem typeB_parameter_bound {k t a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hab : a * b ∣ k + 1 + t) (hsum : a + b = 3 + 4 * t) :
    t ≤ (k - 1) / 3 := by
  have hsum_le := positive_sum_le_product_add_one ha hb
  have hprod_le : a * b ≤ k + 1 + t := Nat.le_of_dvd (by omega) hab
  omega

/-- JSON Proposition 1.1.38: the Type A divisor/congruence criterion
forces the same bound on the auxiliary parameter. -/
theorem typeA_parameter_bound {k t w : ℕ} (hw : 0 < w)
    (hdiv : w ∣ k + 1 + t) (hcong : 3 + 4 * t ∣ w + 1) :
    t ≤ (k - 1) / 3 := by
  have hwle : w ≤ k + 1 + t := Nat.le_of_dvd (by omega) hdiv
  have hmodle : 3 + 4 * t ≤ w + 1 := Nat.le_of_dvd (by omega) hcong
  omega

/-- JSON Remark 1.1.39: the displayed `k=3u+1,t=u` construction reaches
the parameter bound, using `w=k+1+t`. -/
theorem parameter_bound_sharp_example (u : ℕ) :
    let k := 3 * u + 1
    let t := u
    t = (k - 1) / 3 ∧
      ∃ w : ℕ, 0 < w ∧ w ∣ k + 1 + t ∧ (3 + 4 * t) ∣ w + 1 := by
  dsimp
  constructor
  · omega
  · refine ⟨4 * u + 2, by omega, ?_, ?_⟩
    · exact ⟨1, by omega⟩
    · exact ⟨1, by omega⟩

end ESExperiment.Elementary
