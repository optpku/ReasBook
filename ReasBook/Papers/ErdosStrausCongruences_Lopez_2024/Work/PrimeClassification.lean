/-
Authors: Yankun Wang
-/

import ErdosStrausCongruences_Lopez_2024.ESExperiment.Base
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Linarith

namespace ESExperiment

/-- Every Type B first denominator is less than p, even without primality. -/
theorem typeB_first_denominator_lt {p d u v : ℕ} (hp : 2 ≤ p)
    (hd : 0 < d) (hu : 0 < u) (hv : 0 < v)
    (he : 4 * (d * (u * v)) = p + u + v) : d * u * v < p := by
  have hs := positive_add_le_mul_add_one hu hv
  have hprod : u * v ≤ d * (u * v) := Nat.le_mul_of_pos_left (u * v) hd
  have hlinear : 3 * (d * (u * v)) ≤ p + 1 := by omega
  have hlt : d * (u * v) < p := by omega
  simpa [Nat.mul_assoc] using hlt

/-- The prime-only Type II classification is separate from the general
Type B existence equivalence. -/
theorem prime_typeBWith_typeII {p d u v : ℕ} (hp : Nat.Prime p)
    (hd : 0 < d) (hu : 0 < u) (hv : 0 < v)
    (he : 4 * (d * (u * v)) = p + u + v) :
    TypeII p (d * u * v) (d * u * p) (d * v * p) := by
  refine ⟨typeBWith_solution hp.pos hd hu hv he, ?_, ?_, ?_⟩
  · simp
  · simp
  · apply hp.coprime_iff_not_dvd.mpr
    exact Nat.not_dvd_of_pos_of_lt (Nat.mul_pos (Nat.mul_pos hd hu) hv)
      (typeB_first_denominator_lt hp.two_le hd hu hv he)

theorem prime_typeB_hasTypeII {p : ℕ} (hp : Nat.Prime p) (h : TypeB p) : HasTypeII p := by
  obtain ⟨d, hd, u, v, hu, hv, he⟩ := h
  exact ⟨d * u * v, d * u * p, d * v * p, prime_typeBWith_typeII hp hd hu hv he⟩

/-- An ordered solution has its least denominator strictly below n. -/
theorem ordered_solution_first_lt {p x y z : ℕ}
    (h : Solution p x y z) (hxy : x ≤ y) (hxz : x ≤ z) : x < p := by
  obtain ⟨hp, hx, hy, hz, he⟩ := h
  have hyz : 0 < y * z := Nat.mul_pos hy hz
  have hxz' : x * z ≤ y * z := Nat.mul_le_mul_right z hxy
  have hxy' : x * y ≤ y * z := by
    simpa [Nat.mul_comm] using Nat.mul_le_mul_left y hxz
  have hs : y * z + x * z + x * y ≤ 3 * (y * z) := by omega
  have hm : (4 * x) * (y * z) ≤ (3 * p) * (y * z) := by
    calc
      (4 * x) * (y * z) = 4 * x * y * z := by ring
      _ = p * (y * z + x * z + x * y) := he
      _ ≤ p * (3 * (y * z)) := Nat.mul_le_mul_left p hs
      _ = (3 * p) * (y * z) := by ring
  have h4 : 4 * x ≤ 3 * p := Nat.le_of_mul_le_mul_right hm hyz
  omega

/-- The prime Type A classification in the source's convention u<=v. -/
theorem prime_sorted_typeAWith_typeII {p d u v : ℕ} (hp : Nat.Prime p)
    (hA : TypeAWith p d u v) (huv : u ≤ v) :
    TypeII p (d * u) (d * v) (d * u * v) := by
  have hs := typeAWith_solution hp.pos hA
  obtain ⟨hd, hu, hv, he⟩ := hA
  have hdupos : 0 < d * u := Nat.mul_pos hd hu
  have hlt : d * u < p := ordered_solution_first_lt hs
    (Nat.mul_le_mul_left d huv) (Nat.le_mul_of_pos_right (d * u) hv)
  have hnot : ¬p ∣ d * u := Nat.not_dvd_of_pos_of_lt hdupos hlt
  have hpv : p ∣ v := by
    by_cases htwo : p = 2
    · subst p
      have hdu : d * u = 1 := by omega
      have hd1 : d = 1 := Nat.eq_one_of_mul_eq_one_right hdu
      have hu1 : u = 1 := Nat.eq_one_of_mul_eq_one_left hdu
      subst d
      subst u
      simp only [Nat.one_mul] at he
      have hv2 : v = 2 := by omega
      simp [hv2]
    · have hn4 : ¬p ∣ 4 := by
        intro hh
        have h2 : p ∣ 2 := hp.dvd_of_dvd_pow (show p ∣ 2 ^ 2 by simpa using hh)
        exact htwo ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h2)
      have hdiv : p ∣ 4 * (d * (u * v)) := by
        rw [he]
        exact ⟨1 + u + v, rfl⟩
      have hdiv' : p ∣ (4 * (d * u)) * v := by
        simpa [Nat.mul_assoc] using hdiv
      rcases hp.dvd_mul.mp hdiv' with hleft | hright
      · rcases hp.dvd_mul.mp hleft with h4 | hdu
        · exact False.elim (hn4 h4)
        · exact False.elim (hnot hdu)
      · exact hright
  obtain ⟨w, hw⟩ := hpv
  refine ⟨hs, ?_, ?_, hp.coprime_iff_not_dvd.mpr hnot⟩
  · rw [hw]
    simp [Nat.mul_left_comm]
  · rw [hw]
    simp [Nat.mul_comm, Nat.mul_left_comm]

theorem prime_typeA_hasTypeII {p : ℕ} (hp : Nat.Prime p)
    (hA : HasTypeA p) : HasTypeII p := by
  obtain ⟨d, u, v, hd, hu, hv, he⟩ := hA
  by_cases huv : u ≤ v
  · exact ⟨d * u, d * v, d * u * v,
      prime_sorted_typeAWith_typeII hp ⟨hd, hu, hv, he⟩ huv⟩
  · have he' : 4 * (d * (v * u)) = p * (1 + v + u) := by
      simpa [Nat.mul_comm, Nat.add_comm, Nat.add_left_comm] using he
    exact ⟨d * v, d * u, d * v * u,
      prime_sorted_typeAWith_typeII hp ⟨hd, hv, hu, he'⟩ (by omega)⟩

theorem prime_sorted_typeA_parameters_coprime {p d u v : ℕ} (hp : Nat.Prime p)
    (hA : TypeAWith p d u v) (huv : u ≤ v) : Nat.Coprime u v := by
  have hII := prime_sorted_typeAWith_typeII hp hA huv
  have hc : Nat.Coprime p (d * u) := hII.2.2.2
  have hnot : ¬p ∣ d * u := hp.coprime_iff_not_dvd.mp hc
  obtain ⟨hd, hu, hv, he⟩ := hA
  apply Nat.coprime_of_dvd
  intro q hq hqu hqv
  have hnotsum : ¬q ∣ 1 + u + v := by
    intro hqs
    have hsum : q ∣ u + v := Nat.dvd_add hqu hqv
    have hone : q ∣ 1 := by
      have hh := Nat.dvd_sub hqs hsum
      simpa [Nat.add_assoc] using hh
    have hle : q ≤ 1 := Nat.le_of_dvd (by decide) hone
    have hge := hq.two_le
    omega
  have hleft : q ∣ 4 * (d * (u * v)) := by
    obtain ⟨r, hr⟩ := hqu
    refine ⟨4 * d * r * v, ?_⟩
    rw [hr]
    ring
  rw [he] at hleft
  have hqp : q ∣ p := (hq.dvd_mul.mp hleft).resolve_right hnotsum
  have hqp' : q = p := (Nat.prime_dvd_prime_iff_eq hq hp).mp hqp
  subst q
  apply hnot
  obtain ⟨r, hr⟩ := hqu
  exact ⟨d * r, by rw [hr]; ring⟩

theorem prime_typeA_parameters_coprime {p d u v : ℕ} (hp : Nat.Prime p)
    (hA : TypeAWith p d u v) : Nat.Coprime u v := by
  by_cases huv : u ≤ v
  · exact prime_sorted_typeA_parameters_coprime hp hA huv
  · obtain ⟨hd, hu, hv, he⟩ := hA
    have he' : 4 * (d * (v * u)) = p * (1 + v + u) := by
      simpa [Nat.mul_comm, Nat.add_comm, Nat.add_left_comm] using he
    exact (prime_sorted_typeA_parameters_coprime hp ⟨hd, hv, hu, he'⟩ (by omega)).symm

end ESExperiment
