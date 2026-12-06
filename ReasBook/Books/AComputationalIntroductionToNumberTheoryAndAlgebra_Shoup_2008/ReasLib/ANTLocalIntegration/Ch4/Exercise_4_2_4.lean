/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.IntRAM
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.Euclid

/-! # Exercise 4 2 4: faithful source Euclid trace and bit-RAM contract. -/

@[expose] public section

open Asymptotics ANTLocal.IntRAM ANTLocal

namespace ANT.Ch4

theorem euclid_strict_coefficients_and_final_row (a b : ℕ) (hab : b ≤ a) :
    (∀ i : ℕ, 2 ≤ i → i ≤ Euclid.divisions a b →
      |Euclid.t a b i| < |Euclid.t a b (i + 1)| ∧
      (Euclid.r a b (i - 1) : ℤ) * |Euclid.t a b i| < a) ∧
    (∀ i : ℕ, 3 ≤ i → i ≤ Euclid.divisions a b →
      |Euclid.s a b i| < |Euclid.s a b (i + 1)| ∧
      (Euclid.r a b (i - 1) : ℤ) * |Euclid.s a b i| < b) ∧
    (∀ i : ℕ, i ≤ Euclid.divisions a b + 1 → Euclid.s a b i * Euclid.t a b i ≤ 0) ∧
    (0 < Nat.gcd a b →
      (Euclid.s a b (Euclid.divisions a b + 1)).natAbs = b / Nat.gcd a b ∧
      (Euclid.t a b (Euclid.divisions a b + 1)).natAbs = a / Nat.gcd a b) := by sorry

end ANT.Ch4

end
