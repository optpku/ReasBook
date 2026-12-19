/-
Authors: Yankun Wang
-/

import UnitaryCoprimePairs_LiuLu_2026.Paper.ArithmeticAsymptotics
import Mathlib.Algebra.GCDMonoid.Nat
import Mathlib.Data.Finset.Prod

/-! Divisor-count bounds used by Lemma 2.1's third error estimate.
These bounds do not require coprimality of the two arguments. -/
namespace Paper

/-- Every divisor of a product is the product of a divisor of each factor.
Counting the finite image gives submultiplicativity of the divisor count. -/
theorem card_divisors_mul_le (a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    (a*b).divisors.card ≤ a.divisors.card * b.divisors.card := by
  have hsub : (a*b).divisors ⊆
      (a.divisors ×ˢ b.divisors).image (fun z : ℕ × ℕ ↦ z.1 * z.2) := by
    intro d hd
    obtain ⟨d₁, d₂, h₁, h₂, heq⟩ :=
      exists_dvd_and_dvd_of_dvd_mul (Nat.mem_divisors.mp hd).1
    exact Finset.mem_image.mpr ⟨(d₁, d₂),
      Finset.mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨h₁, ha.ne'⟩,
        Nat.mem_divisors.mpr ⟨h₂, hb.ne'⟩⟩, heq.symm⟩
  calc
    (a*b).divisors.card ≤
        ((a.divisors ×ˢ b.divisors).image (fun z : ℕ × ℕ ↦ z.1*z.2)).card :=
      Finset.card_le_card hsub
    _ ≤ (a.divisors ×ˢ b.divisors).card := Finset.card_image_le
    _ = a.divisors.card * b.divisors.card := Finset.card_product _ _

/-- A divisor of lcm(a,b) is a divisor of a*b, and hence the same product bound applies. -/
theorem card_divisors_lcm_le (a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    (Nat.lcm a b).divisors.card ≤ a.divisors.card * b.divisors.card := by
  exact (Finset.card_le_card (Nat.divisors_subset_of_dvd
    (Nat.mul_ne_zero ha.ne' hb.ne') (Nat.lcm_dvd_mul a b))).trans
      (card_divisors_mul_le a b ha hb)

/-- Real-valued version for the paper's tau convention. -/
theorem tau_lcm_le (a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    tau (Nat.lcm a b) ≤ tau a * tau b := by
  simp only [tau, ← Nat.cast_mul]
  exact Nat.cast_le.mpr (card_divisors_lcm_le a b ha hb)

/-- The error bound required by the joint-unitary counting estimate. -/
theorem tau_mul_lcm_le (a b q : ℕ) (ha : 0 < a) (hb : 0 < b) (hq : 0 < q) :
    tau (q * Nat.lcm a b) ≤ tau (a*q) * tau (b*q) := by
  have heq : q * Nat.lcm a b = Nat.lcm (a*q) (b*q) := by
    rw [Nat.lcm_mul_right]
    exact Nat.mul_comm q (Nat.lcm a b)
  rw [heq]
  exact tau_lcm_le (a*q) (b*q) (Nat.mul_pos ha hq) (Nat.mul_pos hb hq)

/-- The same bound with the source's lcm-first multiplication order. -/
theorem tau_lcm_mul_le (a b q : ℕ) (ha : 0 < a) (hb : 0 < b) (hq : 0 < q) :
    tau (Nat.lcm a b * q) ≤ tau (a*q) * tau (b*q) := by
  simpa only [Nat.mul_comm q (Nat.lcm a b)] using tau_mul_lcm_le a b q ha hb hq

end Paper
