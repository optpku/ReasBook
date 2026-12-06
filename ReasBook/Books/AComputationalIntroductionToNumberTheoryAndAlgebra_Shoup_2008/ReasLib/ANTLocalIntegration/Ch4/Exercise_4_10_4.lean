/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.IntRAM
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.Euclid
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.List.OfFn

/-! # Exercise 4 10 4: source-faithful local Statement stage.
Any conjectural or cost-model premises are explicit; proofs may remain sorry. -/

@[expose] public section

open ANTLocal ANTLocal.IntRAM

namespace ANT.Ch4

/-- Wiener small-secret-exponent attack. The program receives n,e only;
its code and uniform polynomial bound cannot depend on the secret factors/d.
(3d)^4<n is the exact positive-integer form of d<n^(1/4)/3. -/
theorem wiener_small_exponent_recovery :
    ∃ program : Program, ∃ K : ℝ, 0 < K ∧ ∃ exponent C memDegree : ℕ,
      0 < C ∧ ∀ p q d e : ℕ, Nat.Prime p → Nat.Prime q → p ≠ q →
        bitLength p = bitLength q →
        1 < d → d < (p - 1) * (q - 1) → 1 < e → e < (p - 1) * (q - 1) →
        Nat.ModEq ((p - 1) * (q - 1)) (d * e) 1 → (3 * d) ^ 4 < p * q →
        ComputesWithin program [((p * q : ℕ) : ℤ), (e : ℤ)] [(d : ℤ)]
          (K * (bitLength (p * q) : ℝ) ^ exponent) C memDegree := by sorry

/-- The exact arithmetic hint, tied to the actual EEA(n,e) coefficient rows. -/
theorem wiener_reconstruction_row (p q d e : ℕ) (hp : Nat.Prime p) (hq : Nat.Prime q)
    (hne : p ≠ q) (hbits : bitLength p = bitLength q)
    (hd : 1 < d) (hd' : d < (p - 1) * (q - 1))
    (he : 1 < e) (he' : e < (p - 1) * (q - 1))
    (hinv : Nat.ModEq ((p - 1) * (q - 1)) (d * e) 1) (hsmall : (3 * d) ^ 4 < p * q) :
    ∃ k : ℕ, 0 < k ∧ k < d ∧ e * d = 1 + (p - 1) * (q - 1) * k ∧
      (((p * q * k : ℕ) : ℤ) - (e * d : ℕ)).natAbs ^ 4 < (p * q) ^ 3 ∧
      ∃ i : ℕ, 1 ≤ i ∧ i ≤ Euclid.divisions (p * q) e + 1 ∧
        Euclid.s (p * q) e i = k ∧ Euclid.t (p * q) e i = -(d : ℤ) := by sorry

end ANT.Ch4

end
