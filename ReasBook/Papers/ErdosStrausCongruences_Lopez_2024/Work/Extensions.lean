/-
Authors: Yankun Wang
-/

import ErdosStrausCongruences_Lopez_2024.ESExperiment.Base
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.IntervalCases
import Mathlib.Data.Nat.Factorial.Basic

namespace ESExperiment

/-- The standard even-denominator identity used in Theorem 10. -/
theorem even_hasES (m : ℕ) (hm : 0 < m) : HasES (2 * m) := by
  refine ⟨m, 2*m, 2*m, ?_⟩
  refine ⟨by omega, hm, by omega, by omega, ?_⟩
  ring

/-- The standard identity for values congruent to three modulo four. -/
theorem fourKAddThree_hasES (k : ℕ) : HasES (4*k+3) := by
  refine ⟨k+1, 2*(4*k+3)*(k+1), 2*(4*k+3)*(k+1), ?_⟩
  refine ⟨by omega, by omega, by positivity, by positivity, ?_⟩
  ring

/-- Concrete counterexample to the assertion that Type B scales. -/
theorem not_typeB_four_extension : ¬ TypeB 4 := by
  rintro ⟨d, hd, u, v, hu, hv, he⟩
  have hl := positive_add_le_mul_add_one hu hv
  have hm : (4*d-1)*(u*v) + u*v = 4*(d*(u*v)) := by
    have hd1 : (4*d-1)+1 = 4*d := by omega
    calc
      (4*d-1)*(u*v)+u*v = ((4*d-1)+1)*(u*v) := by ring
      _ = 4*(d*(u*v)) := by rw [hd1]; ring
  have hduv : 1 ≤ u*v := Nat.mul_pos hu hv
  have hd3 : 3 ≤ 4*d-1 := by omega
  have hprod := Nat.mul_le_mul_right (u*v) hd3
  have huv : u*v ≤ 2 := by omega
  have hu2 : u ≤ 2 := by
    have hle := Nat.mul_le_mul_left u (show 1 ≤ v by omega)
    simp only [Nat.mul_one] at hle
    omega
  have hv2 : v ≤ 2 := by
    have hle := Nat.mul_le_mul_right v (show 1 ≤ u by omega)
    simp only [Nat.one_mul] at hle
    omega
  interval_cases u <;> interval_cases v <;> simp_all
  all_goals omega

theorem typeB_scaling_not_preserved : ¬ (∀ n m : ℕ, 0 < m → TypeB n → TypeB (m*n)) := by
  intro h
  exact not_typeB_four_extension (h 2 2 (by decide) typeB_two)

/-- A finite bound derived from the equation, rather than an arbitrary search cutoff. -/
theorem typeB_variable_bounds {p d u v : ℕ} (hd : 0 < d) (hu : 0 < u) (hv : 0 < v)
    (he : 4 * (d * (u * v)) = p + u + v) : u ≤ p + 1 ∧ v ≤ p + 1 := by
  have hadd := positive_add_le_mul_add_one hu hv
  have hprod := Nat.mul_le_mul_right (u*v) (show 4 ≤ 4*d by omega)
  have hfour : 4*(u*v) ≤ 4*(d*(u*v)) := by
    simpa only [Nat.mul_assoc] using hprod
  have huv : u*v ≤ p+1 := by omega
  have huuv : u ≤ u*v := by
    have h := Nat.mul_le_mul_left u (show 1 ≤ v by omega)
    simpa only [Nat.mul_one] using h
  have hvuv : v ≤ u*v := by
    have h := Nat.mul_le_mul_right v (show 1 ≤ u by omega)
    simpa only [Nat.one_mul] using h
  exact ⟨huuv.trans huv, hvuv.trans huv⟩

/-- The paper's concrete example n=15 has no Type B solution, proved by a
complete finite domain justified by the preceding bounds. -/
theorem not_typeB_fifteen : ¬ TypeB 15 := by
  rintro ⟨d, hd, u, v, hu, hv, he⟩
  have hdb := typeB_witness_d_bound (p:=15) (by decide) hd hu hv he
  have hb := typeB_variable_bounds hd hu hv he
  have hcheck : ∀ d : Fin 3, ∀ u v : Fin 17,
      0 < d.val → 0 < u.val → 0 < v.val →
        4*(d.val*(u.val*v.val)) ≠ 15+u.val+v.val := by decide
  exact hcheck ⟨d, by omega⟩ ⟨u, by omega⟩ ⟨v, by omega⟩ hd hu hv he

/-- The Egyptian-order-two divisor construction needed in the factorial proof. -/
theorem ES_of_complementary_divisors {K d u v : ℕ} (hK : 0 < K)
    (hd : 0 < d) (hdK : d ≤ K) (hu : 0 < u) (hv : 0 < v)
    (huK : u ∣ K) (hvK : v ∣ K) (hs : u + v = 4 * d - 1) :
    HasES (4*(K-d)+1) := by
  let Y := K/u
  let Z := K/v
  let p := 4*(K-d)+1
  have hY : u*Y = K := Nat.mul_div_cancel' huK
  have hZ : v*Z = K := Nat.mul_div_cancel' hvK
  have hy : 0 < Y := Nat.div_pos (Nat.le_of_dvd hK huK) hu
  have hz : 0 < Z := Nat.div_pos (Nat.le_of_dvd hK hvK) hv
  have hq : (4*d-1)*(Y*Z) = K*(Y+Z) := by
    calc
      (4*d-1)*(Y*Z) = (u+v)*(Y*Z) := by rw [hs]
      _ = (u*Y)*Z+(v*Z)*Y := by ring
      _ = K*(Y+Z) := by rw [hY, hZ]; ring
  have hsum : 4*K = p+(4*d-1) := by dsimp [p]; omega
  have hmain : 4*K*(Y*Z) = p*(Y*Z)+K*(Y+Z) := by
    rw [hsum, Nat.add_mul, hq]
  refine ⟨K, p*Y, p*Z, ?_⟩
  refine ⟨by omega, hK, Nat.mul_pos (by dsimp [p]; omega) hy,
    Nat.mul_pos (by dsimp [p]; omega) hz, ?_⟩
  calc
    4*K*(p*Y)*(p*Z) = (p*p)*(4*K*(Y*Z)) := by ring
    _ = (p*p)*(p*(Y*Z)+K*(Y+Z)) := by rw [hmain]
    _ = p*((p*Y)*(p*Z)+K*(p*Z)+K*(p*Y)) := by ring

/-- Correct factorial witnesses for every d in the claimed interval. -/
theorem factorial_interval_hasES (N d : ℕ) (hd : 0 < d) (hdN : 2 * d ≤ N) :
    HasES (4*(N.factorial-d)+1) := by
  have hKN : N ≤ N.factorial := Nat.self_le_factorial N
  apply ES_of_complementary_divisors (u:=2*d-1) (v:=2*d)
  · exact Nat.factorial_pos N
  · exact hd
  · omega
  · omega
  · omega
  · exact Nat.dvd_factorial (by omega) (by omega)
  · exact Nat.dvd_factorial (by omega) hdN
  · omega

/-- The lower member of the polynomial pair from Appendix I. -/
def PairLower (s t : ℕ) : ℕ := 4 * (2*s+1+(4*s+3)*t)+1

/-- The upper member of the polynomial pair from Appendix I. -/
def PairUpper (s t : ℕ) : ℕ := PairLower s t + 4*s

theorem pair_lower_typeB (s t : ℕ) : TypeB (PairLower s t) := by
  refine ⟨s+1, by omega, 1, 2+4*t, by decide, by omega, ?_⟩
  dsimp [PairLower]
  ring

theorem pair_upper_typeA (s t : ℕ) : HasTypeA (PairUpper s t) := by
  refine ⟨1, 3*s+2+4*(s+1)*t, (s+1)*PairUpper s t, ?_⟩
  refine ⟨by decide, by omega, Nat.mul_pos (by omega) (by dsimp [PairUpper, PairLower]; omega), ?_⟩
  dsimp [PairUpper, PairLower]
  ring

theorem pair_lower_hasES (s t : ℕ) : HasES (PairLower s t) :=
  typeB_hasES (by dsimp [PairLower]; omega) (pair_lower_typeB s t)

theorem pair_upper_hasES (s t : ℕ) : HasES (PairUpper s t) :=
  hasTypeA_hasES (by dsimp [PairUpper, PairLower]; omega) (pair_upper_typeA s t)

theorem pair_residue_distance (s t : ℕ) :
    PairLower s t % 4 = 1 ∧ PairUpper s t % 4 = 1 ∧
      PairUpper s t = PairLower s t + 4*s := by
  dsimp [PairUpper, PairLower]
  omega

/-- Explicit unboundedness witnesses the infinitely many pairs asserted in the source. -/
theorem arbitrarily_large_ES_pairs (s N : ℕ) (hs : 0 < s) :
    ∃ p q : ℕ, N < p ∧ p < q ∧ p % 4 = 1 ∧ q % 4 = 1 ∧
      q = p + 4*s ∧ HasES p ∧ HasES q := by
  refine ⟨PairLower s (N+1), PairUpper s (N+1), ?_, ?_, ?_⟩
  · dsimp [PairLower]
    nlinarith
  · dsimp [PairUpper]
    omega
  · obtain ⟨hl, hu, he⟩ := pair_residue_distance s (N+1)
    exact ⟨hl, hu, he, pair_lower_hasES s (N+1), pair_upper_hasES s (N+1)⟩

namespace SourcePolynomial

def P (x y t : ℤ) : ℤ := (4*x*y-1)*(3+4*t)-4*x^2*y
def Q (x y t : ℤ) : ℤ := (4*x*y-1)*(3+4*t)-4*y
def R (x y t z : ℤ) : ℤ := (4*x*y*z-1)*(3+4*t)-4*x^2*y
def S (x y t : ℤ) : ℤ := R x 1 t y

theorem R_at_one (x y t : ℤ) : R x y t 1 = P x y t := by
  simp [R, P]

theorem R_first_one (x y t : ℤ) : R 1 y t x = Q x y t := by
  dsimp [R, Q]
  ring

/-- The correct signed identity. The printed positive sign is a source error. -/
theorem P_sub_Q (x y t : ℤ) : P x y t-Q x y t = -4*y*(x+1)*(x-1) := by
  dsimp [P, Q]
  ring

/-- A small concrete witness that the sign as printed cannot be retained as a theorem. -/
theorem printed_positive_difference_false :
    P 2 1 0-Q 2 1 0 ≠ 4*(1:ℤ)*(2+1)*(2-1) := by
  norm_num [P, Q]

theorem P_one_eq_Q_one (y t : ℤ) : P 1 y t = Q 1 y t := by
  simp [P, Q]

theorem P_eq_Q_iff_nonnegative {x y t : ℤ} (hx : 0 ≤ x) (hy : 0 < y) :
    P x y t = Q x y t ↔ x = 1 := by
  constructor
  · intro h
    have hd := P_sub_Q x y t
    have hzero : -4*y*(x+1)*(x-1) = 0 := by rw [← hd, h]; ring
    have hnonzero : -4*y*(x+1) ≠ 0 := by
      apply mul_ne_zero
      · exact mul_ne_zero (by norm_num) (by omega)
      · omega
    exact sub_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_left hnonzero)
  · rintro rfl
    exact P_one_eq_Q_one y t

theorem P_eq_Q_iff {x y t : ℤ} (hx : 0 < x) (hy : 0 < y) :
    P x y t = Q x y t ↔ x = 1 :=
  P_eq_Q_iff_nonnegative (by omega) hy

theorem P_eq_Q_nat_iff (x y t : ℕ) (hy : 0 < y) :
    P x y t = Q x y t ↔ x = 1 := by
  have h := P_eq_Q_iff_nonnegative (x := (x : ℤ)) (y := (y : ℤ)) (t := (t : ℤ))
    (by omega) (by exact_mod_cast hy)
  constructor
  · intro he
    have hx : (x : ℤ) = 1 := h.mp he
    exact_mod_cast hx
  · rintro rfl
    exact P_one_eq_Q_one y t

theorem R_middle_one (x t z : ℤ) :
    R x 1 t z = (4*x*z-1)*(3+4*t)-4*x^2 := by
  simp [R]

theorem S_sub_P (x y t : ℤ) : S x y t-P x y t = 4*x^2*(y-1) := by
  dsimp [S, R, P]
  ring

theorem S_P_distance (s t : ℤ) : S 1 (s+1) t-P 1 (s+1) t = 4*s := by
  dsimp [S, R, P]
  ring

theorem pair_lower_is_P (s t : ℕ) :
    (PairLower s t : ℤ) = P 1 ((s:ℤ)+1) t := by
  dsimp [PairLower, P]
  ring

theorem pair_upper_is_S (s t : ℕ) :
    (PairUpper s t : ℤ) = S 1 ((s:ℤ)+1) t := by
  dsimp [PairUpper, PairLower, S, R]
  ring

end SourcePolynomial
end ESExperiment
