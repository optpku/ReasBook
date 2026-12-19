/-
Authors: Yankun Wang
-/

import ErdosStrausCongruences_Lopez_2024.Work.PrimeClassification

namespace ESExperiment

/-- Positivity rules out three denominators all divisible by the original
numerator parameter; no prime or ordering assumption is needed here. -/
theorem solution_not_all_divisible {p x y z : ℕ} (hs : Solution p x y z) :
    ¬(p ∣ x ∧ p ∣ y ∧ p ∣ z) := by
  rintro ⟨hpx, hpy, hpz⟩
  obtain ⟨hp, hx, hy, hz, he⟩ := hs
  have hpx' : p ≤ x := Nat.le_of_dvd hx hpx
  have hpy' : p ≤ y := Nat.le_of_dvd hy hpy
  have hpz' : p ≤ z := Nat.le_of_dvd hz hpz
  have h1 : p * (y * z) ≤ x * y * z := by
    simpa [Nat.mul_assoc] using Nat.mul_le_mul_right (y * z) hpx'
  have h2 : p * (x * z) ≤ x * y * z := by
    simpa [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using
      Nat.mul_le_mul_right (x * z) hpy'
  have h3 : p * (x * y) ≤ x * y * z := by
    simpa [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using
      Nat.mul_le_mul_right (x * y) hpz'
  have hbound : p * (y * z + x * z + x * y) ≤ 3 * (x * y * z) := by
    calc
      p * (y * z + x * z + x * y) = p * (y * z) + p * (x * z) + p * (x * y) := by ring
      _ ≤ 3 * (x * y * z) := by omega
  have hpositive : 0 < x * y * z := Nat.mul_pos (Nat.mul_pos hx hy) hz
  have he' : 4 * (x * y * z) = p * (y * z + x * z + x * y) := by
    simpa [Nat.mul_assoc] using he
  omega

theorem prime_solution_divisible_typeII {p x y z : ℕ} (hp : Nat.Prime p)
    (hs : Solution p x y z) (hpy : p ∣ y) (hpz : p ∣ z) : TypeII p x y z := by
  have hnot : ¬p ∣ x := by
    intro hpx
    exact solution_not_all_divisible hs ⟨hpx, hpy, hpz⟩
  refine ⟨hs, ?_, ?_, hp.coprime_iff_not_dvd.mpr hnot⟩
  · obtain ⟨r, rfl⟩ := hpy
    simp
  · obtain ⟨r, rfl⟩ := hpz
    simp

theorem prime_sigma_typeII {p a b c d : ℕ} (hp : Nat.Prime p)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (he : 4 * a * b * c * d = a + b + p * c) :
    TypeII p (a * b * d) (a * c * d * p) (b * c * d * p) := by
  have hs : Solution p (a * b * d) (a * c * d * p) (b * c * d * p) := by
    refine ⟨hp.pos, Nat.mul_pos (Nat.mul_pos ha hb) hd,
      Nat.mul_pos (Nat.mul_pos (Nat.mul_pos ha hc) hd) hp.pos,
      Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hb hc) hd) hp.pos, ?_⟩
    calc
      4 * (a * b * d) * (a * c * d * p) * (b * c * d * p) =
          (a * b * c * d ^ 2 * p ^ 2) * (4 * a * b * c * d) := by ring
      _ = (a * b * c * d ^ 2 * p ^ 2) * (a + b + p * c) := by rw [he]
      _ = p * ((a * c * d * p) * (b * c * d * p) +
          (a * b * d) * (b * c * d * p) +
          (a * b * d) * (a * c * d * p)) := by ring
  exact prime_solution_divisible_typeII hp hs
    ⟨a * c * d, by ring⟩ ⟨b * c * d, by ring⟩

theorem prime_sigma_coprime {p a b c d : ℕ} (hp : Nat.Prime p)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (he : 4 * a * b * c * d = a + b + p * c) :
    Nat.gcd p (a * b * d) = 1 :=
  (prime_sigma_typeII hp ha hb hc hd he).2.2.2

end ESExperiment
