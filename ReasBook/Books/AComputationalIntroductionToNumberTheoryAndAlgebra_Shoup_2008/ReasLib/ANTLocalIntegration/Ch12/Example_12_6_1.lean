/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.IntRAM
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch12.Exercise_12_6_1_HenselLift
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Nat.Prime.Defs
/-! Solving the linearized Hensel congruence 2bp^f h ≡ a−b² (mod p^(f+1)). -/
@[expose] public section
namespace ANTLocal.Ch12.HenselExample
theorem unique_correction (p f : ℕ) (hp : p.Prime) (hf : 0 < f)
    (a b : ℤ) (hb : ¬ (p : ℤ) ∣ 2*b)
    (hab : b^2 ≡ a [ZMOD ((p^f : ℕ) : ℤ)]) :
    ∃ h : ℤ, 0 ≤ h ∧ h < p ∧
      2*b*((p^f : ℕ):ℤ)*h ≡ a-b^2 [ZMOD ((p^(f+1) : ℕ):ℤ)] ∧
      ∀ h' : ℤ, 2*b*((p^f : ℕ):ℤ)*h' ≡ a-b^2 [ZMOD ((p^(f+1) : ℕ):ℤ)] →
        h' ≡ h [ZMOD (p:ℤ)] := by sorry

theorem correction_gcd (p f : ℕ) (hp : p.Prime) (b : ℤ)
    (hb : ¬ (p : ℤ) ∣ 2 * b) :
    Int.gcd (2 * b * (p : ℤ) ^ f) ((p : ℤ) ^ (f + 1)) = p ^ f := by sorry

theorem correction_from_extended_gcd (p f : ℕ) (hp : p.Prime) (hf : 0 < f)
    (a b : ℤ) (hb : ¬ (p : ℤ) ∣ 2 * b) (hroot : b ^ 2 ≡ a [ZMOD (p : ℤ) ^ f]) :
    let h := ZMod.henselCorrection p f a b
    h < p ∧ 2 * b * (p : ℤ) ^ f * h ≡ a - b ^ 2 [ZMOD (p : ℤ) ^ (f + 1)] := by sorry

open ANTLocal.IntRAM
theorem correction_algorithm :
    ∃ program : Program, ∃ C d storeC storeD : ℕ, 0 < C ∧
      ∀ p f : ℕ, p.Prime → 0 < f → ∀ a b : ℤ, ¬ (p:ℤ) ∣ 2*b →
        b^2 ≡ a [ZMOD ((p^f:ℕ):ℤ)] →
        ∃ h : ℤ, 0 ≤ h ∧ h < p ∧
          2*b*((p^f:ℕ):ℤ)*h ≡ a-b^2 [ZMOD ((p^(f+1):ℕ):ℤ)] ∧
          ComputesWithin program [(p:ℤ),(f:ℤ),a,b] [h]
            ((C*(bitLength (p:ℤ)*f+bitLength a+bitLength b)^d:ℕ):ℝ) storeC storeD := by sorry
end ANTLocal.Ch12.HenselExample
