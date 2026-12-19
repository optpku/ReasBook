/-
Authors: Yankun Wang
-/

import Std
import Lean

/-!
Type B arithmetic after clearing the positive unit-fraction denominators.
This module contains genuine proofs, not statement placeholders.
-/

namespace ESExperiment

def TypeBAt (p d : Nat) : Prop :=
  ∃ u v : Nat, 0 < u ∧ 0 < v ∧ 4 * (d * (u * v)) = p + u + v

def TypeB (p : Nat) : Prop :=
  ∃ d : Nat, 0 < d ∧ TypeBAt p d

def BCongruence (p d : Nat) : Prop :=
  ∃ n : Nat, 0 < n ∧ (4 * d * n - 1) ∣ p + n

def FactorCondition (k : Nat) : Prop :=
  ∃ t a b : Nat, 0 < a ∧ 0 < b ∧ a * b ∣ k + 1 + t ∧ a + b = 3 + 4 * t

theorem typeBAt_iff_congruence (p d : Nat) (hp : 0 < p) (hd : 0 < d) :
    TypeBAt p d ↔ BCongruence p d := by
  constructor
  · rintro ⟨u, v, hu, hv, he⟩
    let A := 4 * d * v
    have hA : 0 < A := Nat.mul_pos (Nat.mul_pos (by decide) hd) hv
    have hmul : 4 * (d * (u * v)) = A * u := by dsimp [A]; ac_rfl
    rw [hmul] at he
    have ha : A = (A - 1) + 1 := by omega
    rw [ha, Nat.add_mul, Nat.one_mul] at he
    refine ⟨v, hv, u, ?_⟩
    dsimp [A] at he
    omega
  · rintro ⟨v, hv, u, he⟩
    have hu : 0 < u := by
      cases u with
      | zero => simp at he; omega
      | succ u => exact Nat.succ_pos u
    let A := 4 * d * v
    have hA : 0 < A := Nat.mul_pos (Nat.mul_pos (by decide) hd) hv
    have ha : A = (A - 1) + 1 := by omega
    have hmul : 4 * (d * (u * v)) = A * u := by dsimp [A]; ac_rfl
    refine ⟨u, v, hu, hv, ?_⟩
    rw [hmul, ha, Nat.add_mul, Nat.one_mul]
    dsimp [A]
    omega

/-- Unlike a fixed-parameter equivalence, global Type B existence quantifies d. -/
theorem typeB_iff_exists_congruence (p : Nat) (hp : 0 < p) :
    TypeB p ↔ ∃ d : Nat, 0 < d ∧ BCongruence p d := by
  constructor
  · rintro ⟨d, hd, h⟩
    exact ⟨d, hd, (typeBAt_iff_congruence p d hp hd).mp h⟩
  · rintro ⟨d, hd, h⟩
    exact ⟨d, hd, (typeBAt_iff_congruence p d hp hd).mpr h⟩

theorem typeB_iff_factorCondition (k : Nat) :
    TypeB (4 * k + 1) ↔ FactorCondition k := by
  constructor
  · rintro ⟨d, hd, u, v, hu, hv, he⟩
    let t := (u + v) / 4
    have hs : u + v = 3 + 4 * t := by dsimp [t]; omega
    have hn : k + 1 + t = d * (u * v) := by omega
    refine ⟨t, u, v, hu, hv, ?_, hs⟩
    exact ⟨d, by simpa [Nat.mul_comm] using hn⟩
  · rintro ⟨t, a, b, ha, hb, hab, hs⟩
    obtain ⟨d, hd⟩ := hab
    have hdp : 0 < d := by
      cases d with
      | zero => simp at hd
      | succ d => exact Nat.succ_pos d
    have hn : d * (a * b) = k + 1 + t := by
      simpa [Nat.mul_comm] using hd.symm
    exact ⟨d, hdp, a, b, ha, hb, by omega⟩

theorem typeB_equation_swap {p d u v : Nat}
    (h : 4 * (d * (u * v)) = p + u + v) :
    4 * (d * (v * u)) = p + v + u := by
  simpa [Nat.mul_comm, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using h

theorem typeB_equation_dvd {p d u v : Nat} (hd : 0 < d) (hv : 0 < v)
    (h : 4 * (d * (u * v)) = p + u + v) :
    (4 * d * v - 1) ∣ p + v := by
  let A := 4 * d * v
  have hA : 0 < A := Nat.mul_pos (Nat.mul_pos (by decide) hd) hv
  have hmul : 4 * (d * (u * v)) = A * u := by dsimp [A]; ac_rfl
  rw [hmul] at h
  have ha : A = (A - 1) + 1 := by omega
  rw [ha, Nat.add_mul, Nat.one_mul] at h
  refine ⟨u, ?_⟩
  dsimp [A] at h
  omega

theorem typeB_equation_both_congruences {p d u v : Nat}
    (hd : 0 < d) (hu : 0 < u) (hv : 0 < v)
    (h : 4 * (d * (u * v)) = p + u + v) :
    (4 * d * u - 1) ∣ p + u ∧ (4 * d * v - 1) ∣ p + v := by
  exact ⟨typeB_equation_dvd hd hu (typeB_equation_swap h), typeB_equation_dvd hd hv h⟩

theorem typeB_modulus_product {p d u v : Nat}
    (hd : 0 < d) (hu : 0 < u) (hv : 0 < v)
    (h : 4 * (d * (u * v)) = p + u + v) :
    (4 * d * u - 1) * (4 * d * v - 1) = 4 * d * p + 1 := by
  let c := 4 * d
  let A := c * u
  let B := c * v
  let a := A - 1
  let b := B - 1
  have hc : 0 < c := Nat.mul_pos (by decide) hd
  have hApos : 0 < A := Nat.mul_pos hc hu
  have hBpos : 0 < B := Nat.mul_pos hc hv
  have hA : a + 1 = A := by dsimp [a]; omega
  have hB : b + 1 = B := by dsimp [b]; omega
  have hAB : A * B = c * p + A + B := by
    calc
      A * B = c * (4 * (d * (u * v))) := by dsimp [A, B, c]; ac_rfl
      _ = c * (p + u + v) := by rw [h]
      _ = c * p + A + B := by simp [Nat.mul_add, A, B]
  have hexpand : A * B = a * b + a + b + 1 := by
    calc
      A * B = (a + 1) * (b + 1) := by rw [hA, hB]
      _ = a * b + a + b + 1 := by
        simp [Nat.mul_add, Nat.add_mul, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]
  have hab : a * b = c * p + 1 := by omega
  simpa [a, b, A, B, c] using hab

theorem typeB_equation_linear {p d u v : Nat} (hd : 0 < d) (hv : 0 < v)
    (h : 4 * (d * (u * v)) = p + u + v) :
    u * (4 * d * v - 1) = p + v := by
  let A := 4 * d * v
  have hA : 0 < A := Nat.mul_pos (Nat.mul_pos (by decide) hd) hv
  have hmul : 4 * (d * (u * v)) = A * u := by dsimp [A]; ac_rfl
  rw [hmul] at h
  have ha : A = (A - 1) + 1 := by omega
  rw [ha, Nat.add_mul, Nat.one_mul] at h
  have hcomm : u * (A - 1) = (A - 1) * u := Nat.mul_comm _ _
  dsimp [A] at h hcomm
  omega

def SwapWitness (p d n : Nat) : Nat :=
  (p + n) / (4 * d * n - 1)

theorem swapWitness_spec {p d n : Nat} (hp : 0 < p) (hd : 0 < d) (hn : 0 < n)
    (h : (4 * d * n - 1) ∣ p + n) :
    0 < SwapWitness p d n ∧
      4 * (d * (SwapWitness p d n * n)) = p + SwapWitness p d n + n := by
  let A := 4 * d * n
  let u := SwapWitness p d n
  have hA : 0 < A := Nat.mul_pos (Nat.mul_pos (by decide) hd) hn
  have hAmul : u * (A - 1) = p + n := by
    exact Nat.div_mul_cancel h
  have hu : 0 < u := by
    have hne : u ≠ 0 := by
      intro hz
      rw [hz, Nat.zero_mul] at hAmul
      omega
    exact Nat.pos_of_ne_zero hne
  refine ⟨hu, ?_⟩
  change 4 * (d * (u * n)) = p + u + n
  have ha : A = (A - 1) + 1 := by omega
  have hmul : 4 * (d * (u * n)) = A * u := by dsimp [A]; ac_rfl
  rw [hmul, ha, Nat.add_mul, Nat.one_mul]
  have hc : u * (A - 1) = (A - 1) * u := Nat.mul_comm _ _
  omega

theorem swapWitness_congruence {p d n : Nat} (hp : 0 < p) (hd : 0 < d) (hn : 0 < n)
    (h : (4 * d * n - 1) ∣ p + n) :
    (4 * d * SwapWitness p d n - 1) ∣ p + SwapWitness p d n := by
  obtain ⟨hu, he⟩ := swapWitness_spec hp hd hn h
  exact (typeB_equation_both_congruences hd hu hn he).1

theorem swapWitness_modulus_product {p d n : Nat} (hp : 0 < p) (hd : 0 < d)
    (hn : 0 < n) (h : (4 * d * n - 1) ∣ p + n) :
    (4 * d * SwapWitness p d n - 1) * (4 * d * n - 1) = 4 * d * p + 1 := by
  obtain ⟨hu, he⟩ := swapWitness_spec hp hd hn h
  exact typeB_modulus_product hd hu hn he

theorem swapWitness_involutive {p d n : Nat} (hp : 0 < p) (hd : 0 < d)
    (hn : 0 < n) (h : (4 * d * n - 1) ∣ p + n) :
    SwapWitness p d (SwapWitness p d n) = n := by
  obtain ⟨hu, he⟩ := swapWitness_spec hp hd hn h
  have hlin := typeB_equation_linear hd hu (typeB_equation_swap he)
  have hpos : 0 < 4 * d * SwapWitness p d n :=
    Nat.mul_pos (Nat.mul_pos (by decide) hd) hu
  have hmod : 0 < 4 * d * SwapWitness p d n - 1 := by
    have hfour : 4 ≤ 4 * d * SwapWitness p d n := by
      have hdu : 1 ≤ d * SwapWitness p d n := Nat.mul_pos hd hu
      have hbound := Nat.mul_le_mul_left 4 hdu
      simpa [Nat.mul_assoc] using hbound
    omega
  change (p + SwapWitness p d n) / (4 * d * SwapWitness p d n - 1) = n
  rw [← hlin]
  exact Nat.mul_div_cancel n hmod

theorem positive_add_le_mul_add_one {a b : Nat} (ha : 0 < a) (hb : 0 < b) :
    a + b ≤ a * b + 1 := by
  by_cases ha1 : a = 1
  · simp [ha1, Nat.add_comm]
  · by_cases hb1 : b = 1
    · simp [hb1]
    · have h := Nat.add_le_mul (show 2 ≤ a by omega) (show 2 ≤ b by omega)
      omega

theorem factor_witness_t_bound {k t a b : Nat} (ha : 0 < a) (hb : 0 < b)
    (hab : a * b ∣ k + 1 + t) (hs : a + b = 3 + 4 * t) :
    t ≤ (k - 1) / 3 := by
  have hadd := positive_add_le_mul_add_one ha hb
  have hprod := Nat.le_of_dvd (show 0 < k + 1 + t by omega) hab
  omega

/-- The source Type B multiplier bound only needs p odd, not primality. -/
theorem typeB_witness_d_bound {p d u v : Nat} (hodd : p % 2 = 1)
    (hd : 0 < d) (hu : 0 < u) (hv : 0 < v)
    (he : 4 * (d * (u * v)) = p + u + v) :
    d ≤ (p + 3) / 8 := by
  have huv : 2 ≤ u * v := by
    by_cases hu1 : u = 1
    · subst u
      by_cases hv1 : v = 1
      · subst v
        simp at he
        omega
      · have hv2 : 2 ≤ v := by omega
        simpa using hv2
    · have h := Nat.mul_le_mul (show 2 ≤ u by omega) (show 1 ≤ v from hv)
      simpa using h
  have hadd := positive_add_le_mul_add_one hu hv
  have hc : 4 * d = (4 * d - 1) + 1 := by omega
  have hlin : (4 * d - 1) * (u * v) + u * v = p + u + v := by
    calc
      (4 * d - 1) * (u * v) + u * v = ((4 * d - 1) + 1) * (u * v) := by
        simp [Nat.add_mul]
      _ = (4 * d) * (u * v) := by rw [← hc]
      _ = 4 * (d * (u * v)) := by ac_rfl
      _ = p + u + v := he
  have hlower := Nat.mul_le_mul_left (4 * d - 1) huv
  omega

theorem typeBAt_d_bound {p d : Nat} (hodd : p % 2 = 1) (hd : 0 < d)
    (h : TypeBAt p d) : d ≤ (p + 3) / 8 := by
  obtain ⟨u, v, hu, hv, he⟩ := h
  exact typeB_witness_d_bound hodd hd hu hv he

theorem typeBAt_sharp_bound_example (d : Nat) (hd : 0 < d) :
    TypeBAt (8 * d - 3) d ∧ d = ((8 * d - 3) + 3) / 8 := by
  constructor
  · refine ⟨1, 2, by decide, by decide, ?_⟩
    simp only [Nat.one_mul]
    omega
  · omega

theorem typeB_two : TypeB 2 := by
  exact ⟨1, by decide, 1, 1, by decide, by decide, by decide⟩

theorem typeB_six : TypeB 6 := by
  exact ⟨2, by decide, 1, 1, by decide, by decide, by decide⟩

theorem typeB_193 : TypeB 193 := by
  exact ⟨5, by decide, 2, 5, by decide, by decide, by decide⟩

theorem typeB_2521 : TypeB 2521 := by
  exact ⟨11, by decide, 2, 29, by decide, by decide, by decide⟩

theorem not_bcongruence_two_two : ¬ BCongruence 2 2 := by
  rintro ⟨n, hn, h⟩
  have hle := Nat.le_of_dvd (show 0 < 2 + n by omega) h
  omega

/-- A kernel-checked counterexample to forgetting the existential d on the left. -/
theorem fixed_global_bridge_false : ¬ (TypeB 2 ↔ BCongruence 2 2) := by
  intro h
  exact not_bcongruence_two_two (h.mp typeB_two)

end ESExperiment
