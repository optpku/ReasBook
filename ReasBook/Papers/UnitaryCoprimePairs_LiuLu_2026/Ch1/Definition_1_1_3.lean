/-
Authors: Yankun Wang
-/

module

public import UnitaryCoprimePairs_LiuLu_2026.Ch1.Definition_1_1_3_UnitaryDivisor

public section

/-- Definition 1.1.3: source positive-input prime-power valuation clause.
The exponent is positive, as required for a prime power in the source sense. -/
theorem unitaryDivisor_prime_pow_valuation {p k a : ℕ} (hp : p.Prime) (ha : a ≠ 0)
    (hk : 0 < k) :
    p ^ k ∈ Nat.unitaryDivisors a ↔ p ^ k ∣ a ∧ k = a.factorization p := by
  rw [Nat.mem_unitaryDivisors]
  exact Nat.unitaryDivisor_prime_pow_iff hp ha hk
