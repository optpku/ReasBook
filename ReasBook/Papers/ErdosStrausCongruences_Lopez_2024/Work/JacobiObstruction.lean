/-
Authors: Yankun Wang
-/

import ErdosStrausCongruences_Lopez_2024.Work.TypeBCore
import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
import Mathlib.Data.Int.ModEq
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace ESExperiment

open scoped NumberTheorySymbols

private theorem jacobi_odd_at_negative_one_class {m q : ℕ}
    (hm : Odd m) (hq4 : q % 4 = 3)
    (hmod : (q : ℤ) % m = (-1 : ℤ) % m) : jacobiSym m q = 1 := by
  have hq : Odd q := Nat.odd_iff.mpr (by omega)
  have hj : jacobiSym q m = jacobiSym (-1) m := jacobiSym.mod_left' hmod
  rcases Nat.odd_mod_four_iff.mp (Nat.odd_iff.mp hm) with hm1 | hm3
  · rw [jacobiSym.quadratic_reciprocity_one_mod_four hm1 hq, hj,
      jacobiSym.at_neg_one hm, ZMod.χ₄_nat_one_mod_four hm1]
  · rw [jacobiSym.quadratic_reciprocity_three_mod_four hm3 hq4, hj,
      jacobiSym.at_neg_one hm, ZMod.χ₄_nat_three_mod_four hm3]
    norm_num

/-- The supplementary Jacobi identity behind source Corollary 1.
Unlike a Legendre-only argument, this handles a composite modulus. -/
theorem jacobi_parameter_one {d n : ℕ} (hd : 0 < d) (hn : 0 < n) :
    jacobiSym (n : ℤ) (4 * d * n - 1) = 1 := by
  let q := 4 * d * n - 1
  have hdn : 0 < d * n := Nat.mul_pos hd hn
  have hqe : q + 1 = 4 * (d * n) := by dsimp [q]; rw [Nat.mul_assoc]; omega
  have hq4 : q % 4 = 3 := by omega
  have hq2 : q % 2 = 1 := by omega
  have hq : Odd q := Nat.odd_iff.mpr hq2
  obtain ⟨e, m, hm, hnm⟩ := Nat.exists_eq_two_pow_mul_odd (Nat.ne_of_gt hn)
  have hqeI : (q : ℤ) + 1 = 4 * (d : ℤ) * (n : ℤ) := by
    exact_mod_cast (show q + 1 = 4 * d * n by simpa [Nat.mul_assoc] using hqe)
  have hnmI : (n : ℤ) = 2 ^ e * (m : ℤ) := by exact_mod_cast hnm
  have hmod : (q : ℤ) % m = (-1 : ℤ) % m := by
    apply Int.modEq_iff_dvd.mpr
    refine ⟨-(4 * (d : ℤ) * 2 ^ e), ?_⟩
    rw [hnmI] at hqeI
    nlinarith [hqeI]
  have hmJ : jacobiSym (m : ℤ) q = 1 :=
    jacobi_odd_at_negative_one_class hm hq4 hmod
  have hpowJ : jacobiSym ((2 : ℤ) ^ e) q = 1 := by
    cases e with
    | zero => simp
    | succ e =>
      have hneven : 2 ∣ n := by
        refine ⟨2 ^ e * m, ?_⟩
        rw [hnm, pow_succ]
        ring
      obtain ⟨l, hl⟩ := hneven
      have hq8 : q % 8 = 7 := by
        have hqe8 : q + 1 = 8 * (d * l) := by rw [hl] at hqe; nlinarith [hqe]
        omega
      rw [jacobiSym.pow_left, jacobiSym.at_two hq,
        ZMod.χ₈_nat_eq_if_mod_eight]
      simp [hq2, hq8]
  change jacobiSym (n : ℤ) q = 1
  rw [hnmI, jacobiSym.mul_left, hpowJ, hmJ]
  norm_num

theorem jacobi_negative_parameter {d n : ℕ} (hd : 0 < d) (hn : 0 < n) :
    jacobiSym (-(n : ℤ)) (4 * d * n - 1) = -1 := by
  have hdn : 0 < d * n := Nat.mul_pos hd hn
  have hqe : (4 * d * n - 1) + 1 = 4 * (d * n) := by
    rw [Nat.mul_assoc]
    omega
  have hq4 : (4 * d * n - 1) % 4 = 3 := by omega
  have hq : Odd (4 * d * n - 1) := Nat.odd_iff.mpr (by omega)
  rw [jacobiSym.neg _ hq, ZMod.χ₄_nat_three_mod_four hq4,
    jacobi_parameter_one hd hn]
  norm_num

theorem prime_parameter_isSquare {d n : ℕ} (hd : 0 < d) (hn : 0 < n)
    (hq : Nat.Prime (4 * d * n - 1)) :
    IsSquare (n : ZMod (4 * d * n - 1)) := by
  letI : Fact (Nat.Prime (4 * d * n - 1)) := ⟨hq⟩
  simpa using ZMod.isSquare_of_jacobiSym_eq_one (jacobi_parameter_one hd hn)

theorem prime_parameter_quadraticResidue {d n : ℕ} (hd : 0 < d) (hn : 0 < n)
    (hq : Nat.Prime (4 * d * n - 1)) :
    ∃ x : ℕ, x ^ 2 % (4 * d * n - 1) = n % (4 * d * n - 1) := by
  let q := 4 * d * n - 1
  letI : NeZero q := ⟨hq.ne_zero⟩
  obtain ⟨r, hr⟩ := prime_parameter_isSquare hd hn hq
  refine ⟨r.val, (ZMod.natCast_eq_natCast_iff' _ _ q).mp ?_⟩
  rw [Nat.cast_pow, ZMod.natCast_zmod_val]
  simpa [pow_two] using hr.symm

theorem jacobi_negative_one_parameter {d n : ℕ} (hd : 0 < d) (hn : 0 < n) :
    jacobiSym (-1) (4 * d * n - 1) = -1 := by
  have hdn : 0 < d * n := Nat.mul_pos hd hn
  have hqe : (4 * d * n - 1) + 1 = 4 * (d * n) := by
    rw [Nat.mul_assoc]
    omega
  have hq4 : (4 * d * n - 1) % 4 = 3 := by omega
  have hq : Odd (4 * d * n - 1) := Nat.odd_iff.mpr (by omega)
  rw [jacobiSym.at_neg_one hq, ZMod.χ₄_nat_three_mod_four hq4]

/-- The Type C congruence forces n to be a quadratic nonresidue, including
for composite moduli. This does not misuse a Legendre-only criterion. -/
theorem typeC_congruence_jacobi {n d m : ℕ} (hd : 0 < d) (hm : 0 < m)
    (hdiv : (4 * d * m - 1) ∣ n + 4 * d ^ 2) :
    jacobiSym (n : ℤ) (4 * d * m - 1) = -1 := by
  let q := 4 * d * m - 1
  have hdm : 0 < d * m := Nat.mul_pos hd hm
  have hqe : q + 1 = 4 * (d * m) := by dsimp [q]; rw [Nat.mul_assoc]; omega
  have hq4 : q % 4 = 3 := by omega
  have hq2 : q % 2 = 1 := by omega
  have hq : Odd q := Nat.odd_iff.mpr hq2
  have hc2 : (2 : ℤ).gcd q = 1 := by
    change Int.gcd (2 : ℕ) q = 1
    rw [Int.gcd_natCast_natCast, ← q.mod_add_div 2, hq2,
      Nat.gcd_add_mul_left_right, Nat.gcd_one_right]
  have hJ4 : jacobiSym 4 q = 1 := by
    rw [show (4 : ℤ) = (2 : ℤ) ^ 2 by norm_num]
    exact jacobiSym.sq_one' hc2
  have hJd : jacobiSym (d : ℤ) q = 1 := by
    simpa [q, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using jacobi_parameter_one hm hd
  have hJrhs : jacobiSym (4 * (d : ℤ) ^ 2) q = 1 := by
    rw [jacobiSym.mul_left, jacobiSym.pow_left, hJ4, hJd]
    norm_num
  obtain ⟨r, hr⟩ := hdiv
  have hrI : (n : ℤ) + 4 * (d : ℤ) ^ 2 = (q : ℤ) * (r : ℤ) := by
    exact_mod_cast hr
  have hmod : (-(n : ℤ)) % q = (4 * (d : ℤ) ^ 2) % q := by
    apply Int.modEq_iff_dvd.mpr
    exact ⟨r, by nlinarith [hrI]⟩
  have hJneg : jacobiSym (-(n : ℤ)) q = 1 := by
    rw [jacobiSym.mod_left' hmod]
    exact hJrhs
  rw [jacobiSym.neg _ hq, ZMod.χ₄_nat_three_mod_four hq4] at hJneg
  change jacobiSym (n : ℤ) q = -1
  omega

theorem typeC_congruence_not_square {n d m : ℕ} (hd : 0 < d) (hm : 0 < m)
    (hdiv : (4 * d * m - 1) ∣ n + 4 * d ^ 2) :
    ¬IsSquare (n : ZMod (4 * d * m - 1)) := by
  simpa using ZMod.nonsquare_of_jacobiSym_eq_neg_one (typeC_congruence_jacobi hd hm hdiv)

theorem typeC_congruence_not_quadraticResidue {n d m : ℕ} (hd : 0 < d) (hm : 0 < m)
    (hdiv : (4 * d * m - 1) ∣ n + 4 * d ^ 2) :
    ¬∃ x : ℕ, x ^ 2 % (4 * d * m - 1) = n % (4 * d * m - 1) := by
  rintro ⟨x, hx⟩
  apply typeC_congruence_not_square hd hm hdiv
  refine ⟨(x : ZMod (4 * d * m - 1)), ?_⟩
  have he := (ZMod.natCast_eq_natCast_iff' (x ^ 2) n (4 * d * m - 1)).mpr hx
  simpa [pow_two] using he.symm

/-- Explicit paired roots from the source's normalized Type C corollary.
Only the displayed pair is asserted, not a classification of every root
for a composite modulus. -/
theorem typeC_congruence_root_pair {n d m : ℕ} (hd : 0 < d) (hm : 0 < m)
    (hdiv : (4 * d * m - 1) ∣ n + 4 * d ^ 2) :
    let q := 4 * d * m - 1
    0 < 2 * d ∧ 2 * d < q ∧ 0 < q - 2 * d ∧
      q ∣ (2 * d) ^ 2 + n ∧ q ∣ (q - 2 * d) ^ 2 + n ∧
      Even (2 * d) ∧ ¬Even (q - 2 * d) ∧ (2 * d) / 2 ∣ d * m := by
  let q := 4 * d * m - 1
  change 0 < 2 * d ∧ 2 * d < q ∧ 0 < q - 2 * d ∧
      q ∣ (2 * d) ^ 2 + n ∧ q ∣ (q - 2 * d) ^ 2 + n ∧
      Even (2 * d) ∧ ¬Even (q - 2 * d) ∧ (2 * d) / 2 ∣ d * m
  have hdm : 0 < d * m := Nat.mul_pos hd hm
  have hqe : q + 1 = 4 * (d * m) := by dsimp [q]; rw [Nat.mul_assoc]; omega
  have hdmge : d ≤ d * m := Nat.le_mul_of_pos_right d hm
  have hlt : 2 * d < q := by omega
  have hq2 : q % 2 = 1 := by omega
  have hfirst : q ∣ (2 * d) ^ 2 + n := by
    convert hdiv using 1
    ring
  have hpair : ((q - 2 * d : ℕ) : ZMod q) = -((2 * d : ℕ) : ZMod q) := by
    rw [Nat.cast_sub (Nat.le_of_lt hlt)]
    simp
  have hfirst0 : (((2 * d) ^ 2 + n : ℕ) : ZMod q) = 0 :=
    (ZMod.natCast_eq_zero_iff _ _).mpr hfirst
  have hsecond0 : (((q - 2 * d) ^ 2 + n : ℕ) : ZMod q) = 0 := by
    rw [Nat.cast_add, Nat.cast_pow, hpair]
    rw [Nat.cast_add, Nat.cast_pow] at hfirst0
    simpa using hfirst0
  have hsecond : q ∣ (q - 2 * d) ^ 2 + n :=
    (ZMod.natCast_eq_zero_iff _ _).mp hsecond0
  have heven : Even (2 * d) := ⟨d, by omega⟩
  have hodd : ¬Even (q - 2 * d) := by
    intro hh
    have hh2 := Nat.even_iff.mp hh
    omega
  have hhalf : (2 * d) / 2 = d := by omega
  refine ⟨by omega, hlt, by omega, hfirst, hsecond, heven, hodd, ?_⟩
  rw [hhalf]
  exact ⟨m, rfl⟩

/-- This proves the square obstruction directly, using the actual
general Type B congruence and the Jacobi identity above. -/
theorem not_typeB_square (s : ℕ) : ¬TypeB (s ^ 2) := by
  rintro ⟨d, hd, u, v, hu, hv, he⟩
  have hdiv := typeB_equation_dvd hd hv he
  obtain ⟨r, hr⟩ := hdiv
  have hrI : (s : ℤ) ^ 2 + (v : ℤ) = (4 * d * v - 1 : ℕ) * (r : ℤ) := by
    exact_mod_cast hr
  have hmod : (s : ℤ) ^ 2 % (4 * d * v - 1 : ℕ) =
      (-(v : ℤ)) % (4 * d * v - 1 : ℕ) := by
    apply Int.modEq_iff_dvd.mpr
    exact ⟨-(r : ℤ), by nlinarith [hrI]⟩
  have hJ : jacobiSym ((s : ℤ) ^ 2) (4 * d * v - 1) = -1 := by
    rw [jacobiSym.mod_left' hmod]
    exact jacobi_negative_parameter hd hv
  rw [jacobiSym.pow_left] at hJ
  have hnneg := sq_nonneg (jacobiSym (s : ℤ) (4 * d * v - 1))
  omega

end ESExperiment
