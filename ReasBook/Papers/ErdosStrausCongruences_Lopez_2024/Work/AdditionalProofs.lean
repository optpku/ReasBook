/-
Authors: Yankun Wang
-/

import ErdosStrausCongruences_Lopez_2024.ESExperiment.Base
import ErdosStrausCongruences_Lopez_2024.Work.TypeAConstruction
import ErdosStrausCongruences_Lopez_2024.Work.Bounds

namespace ESExperiment

/-- The source's constructive divisor parameters produce its Type A congruence. -/
theorem typeA_congruence_of_divisor_parameters {k t w : Nat}
    (hw : 0 < w) (hdiv : w ∣ k + 1 + t) (hres : (3 + 4 * t) ∣ w + 1) :
    let d := (k + 1 + t) / w
    let n := (w + 1) / (3 + 4 * t)
    0 < d ∧ 0 < n ∧ (4 * d * n - 1) ∣ (4 * k + 1) + 4 * d := by
  dsimp
  let d := (k + 1 + t) / w
  let n := (w + 1) / (3 + 4 * t)
  change 0 < d ∧ 0 < n ∧ (4 * d * n - 1) ∣ (4 * k + 1) + 4 * d
  have hd : 0 < d := Nat.div_pos (Nat.le_of_dvd (by omega) hdiv) hw
  have hn : 0 < n := Nat.div_pos (Nat.le_of_dvd (by omega) hres) (by omega)
  have hdw : d * w = k + 1 + t := Nat.div_mul_cancel hdiv
  have hnT : n * (3 + 4 * t) = w + 1 := Nat.div_mul_cancel hres
  have hfour : 4 ≤ 4 * d * n := by
    simpa [Nat.mul_assoc] using Nat.mul_le_mul_left 4 (Nat.mul_pos hd hn)
  have hM : (4 * d * n - 1) + 1 = 4 * d * n := by omega
  have heq : ((4 * k + 1) + 4 * d) + (3 + 4 * t) =
      ((4 * d * n - 1) * (3 + 4 * t)) + (3 + 4 * t) := by
    calc
      ((4 * k + 1) + 4 * d) + (3 + 4 * t) = 4 * (k + 1 + t) + 4 * d := by omega
      _ = 4 * (d * w) + 4 * d := by rw [hdw]
      _ = 4 * d * (w + 1) := by ring
      _ = 4 * d * (n * (3 + 4 * t)) := by rw [hnT]
      _ = (4 * d * n) * (3 + 4 * t) := by ring
      _ = ((4 * d * n - 1) * (3 + 4 * t)) + (3 + 4 * t) := by
        calc
          (4 * d * n) * (3 + 4 * t) = ((4 * d * n - 1) + 1) * (3 + 4 * t) :=
            congrArg (fun a => a * (3 + 4 * t)) hM.symm
          _ = _ := by ring
  exact ⟨hd, hn, 3 + 4 * t, Nat.add_right_cancel heq⟩

/-- This direction needs no primality assumption. -/
theorem hasTypeA_of_ACriterion {k : Nat} (h : ACriterion k) : HasTypeA (4 * k + 1) := by
  obtain ⟨t, w, hw, hdiv, hres⟩ := h
  obtain ⟨hd, hn, hc⟩ := typeA_congruence_of_divisor_parameters hw hdiv hres
  obtain ⟨u, v, hu, hv, he⟩ := typeA_cleared_of_congruence (by omega) hd hn hc
  exact ⟨(k + 1 + t) / w, u, v, hd, hu, hv, he⟩

theorem hasES_of_ACriterion {k : Nat} (h : ACriterion k) : HasES (4 * k + 1) :=
  hasTypeA_hasES (by omega) (hasTypeA_of_ACriterion h)

theorem typeA_explicit_parameters_coprime {p d n : Nat}
    (hd : 0 < d) (hn : 0 < n) (h : (4 * d * n - 1) ∣ p + 4 * d) :
    Nat.Coprime (TypeAParameterU p d n) (p * n) := by
  let u := TypeAParameterU p d n
  let g := Nat.gcd u (p * n)
  have hm : u * (4 * d * n - 1) = p * n + 1 :=
    Nat.div_mul_cancel (typeA_congruence_numerator_dvd hd hn h)
  have hgu : g ∣ u := Nat.gcd_dvd_left _ _
  have hgv : g ∣ p * n := Nat.gcd_dvd_right _ _
  have hg1 : g ∣ p * n + 1 := by
    rw [← hm]
    exact dvd_mul_of_dvd_left hgu _
  have hone : g ∣ 1 := by
    have hx := Nat.dvd_sub hg1 hgv
    simpa using hx
  exact Nat.eq_one_of_dvd_one hone

theorem hasTypeA_twentyFive : HasTypeA 25 := by
  exact ⟨5, 2, 5, by norm_num [TypeAWith]⟩

theorem hasES_even {m : Nat} (hm : 0 < m) : HasES (2 * m) := by
  refine ⟨m, 2 * m, 2 * m, ?_⟩
  refine ⟨by omega, hm, by omega, by omega, ?_⟩
  ring

theorem hasES_fourKAddThree (k : Nat) : HasES (4 * k + 3) := by
  let x := k + 1
  let y := 2 * (4 * k + 3) * (k + 1)
  refine ⟨x, y, y, ?_⟩
  have hx : 0 < x := by dsimp [x]; omega
  have hy : 0 < y := Nat.mul_pos (by omega) (by omega)
  refine ⟨by omega, hx, hy, hy, ?_⟩
  dsimp [x, y]
  ring

/-- Direct fraction examples displayed in the paper. -/
theorem fraction_example_193 : (4 : ℚ) / 193 = 1 / 50 + 1 / 1930 + 1 / 4825 := by norm_num

theorem fraction_example_2521 : (4 : ℚ) / 2521 = 1 / 638 + 1 / 55462 + 1 / 804199 := by norm_num

theorem solution_example_193 : Solution 193 50 1930 4825 := by norm_num [Solution]

theorem solution_example_2521 : Solution 2521 638 55462 804199 := by norm_num [Solution]

/-- The printed sign in P-Q is negative, as confirmed by direct expansion. -/
theorem polynomial_difference_correct (x y t : Int) :
    ((4*x*y-1)*(3+4*t)-4*x*x*y) - ((4*x*y-1)*(3+4*t)-4*y) =
      -4*y*(x+1)*(x-1) := by ring

theorem polynomial_R_x_one (y t z : Int) :
    (4*1*y*z-1)*(3+4*t)-4*1*1*y = (4*z*y-1)*(3+4*t)-4*y := by ring

theorem polynomial_R_z_one (x y t : Int) :
    (4*x*y*1-1)*(3+4*t)-4*x*x*y = (4*x*y-1)*(3+4*t)-4*x*x*y := by ring

theorem polynomial_P_Q_x_one (y t : Int) :
    (4*1*y-1)*(3+4*t)-4*1*1*y = (4*1*y-1)*(3+4*t)-4*y := by ring

/-- Type A scaling keeps the same u,v and multiplies d. -/
theorem typeAWith_scale {p d u v m : Nat} (hm : 0 < m)
    (h : TypeAWith p d u v) : TypeAWith (m * p) (m * d) u v := by
  obtain ⟨hd, hu, hv, he⟩ := h
  refine ⟨Nat.mul_pos hm hd, hu, hv, ?_⟩
  calc
    4 * ((m * d) * (u * v)) = m * (4 * (d * (u * v))) := by ring
    _ = m * (p * (1 + u + v)) := by rw [he]
    _ = (m * p) * (1 + u + v) := by ring

theorem hasTypeA_scale {p m : Nat} (hm : 0 < m) (h : HasTypeA p) :
    HasTypeA (m * p) := by
  obtain ⟨d, u, v, hA⟩ := h
  exact ⟨m*d, u, v, typeAWith_scale hm hA⟩

/-- A complete obstruction, not a search cut off at an arbitrary limit. -/
theorem not_typeB_four : ¬ TypeB 4 := by
  rintro ⟨d, hd, u, v, hu, hv, he⟩
  have hsum := positive_sum_le_mul_add_one hu hv
  have hmin := Nat.mul_le_mul_right (u*v) (show 4 ≤ 4*d by omega)
  have he' : (4*d)*(u*v) = 4+u+v := by simpa [Nat.mul_assoc] using he
  have huv : u*v = 1 := by
    have hpos : 0 < u*v := Nat.mul_pos hu hv
    omega
  have hu1 := Nat.eq_one_of_mul_eq_one_right huv
  have hv1 := Nat.eq_one_of_mul_eq_one_left huv
  rw [hu1, hv1] at he
  omega

/-- The Type B property does not follow the general scaling rule. -/
theorem typeB_scaling_counterexample : TypeB 2 ∧ ¬ TypeB (2 * 2) :=
  ⟨typeB_two, not_typeB_four⟩

end ESExperiment
