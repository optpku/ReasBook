/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch11.Exercise_11_6_14
@[expose] public section
noncomputable section
open scoped ENNReal
namespace AntStatements.Ch11
/-!
See Shoup, *A Computational Introduction to Number Theory and Algebra* (2008), PDF p. 356.








Only the actual Q-condition and resulting attack bound are asserted below. No quantified claim
about “reasonable probability” is introduced. Setting b=40 gives the source's160/80/40 exponents.
-/

theorem short_exponent_leakage_actual_program :
    ∃ program : ANTLocal.IntRAM.Program, ∃ C d K e : ℕ, 0 < C ∧ 0 < K ∧
      ∀ (p : ℕ) [Fact p.Prime] (b : ℕ), 0 < b →
      2^(2*b) ≤ sourceSmallPrimePowerPart p (2^(2*b)) →
      ∀ qs : List ℕ, qs.Nodup → qs.toFinset = sourceSmallPrimes p (2^(2*b)) →
      ∀ γ α : (ZMod p)ˣ, orderOf γ = p - 1 →
      ∀ x : ℕ, x < p - 1 → γ ^ x = α → x < 2^(4*b) →
      ANTLocal.IntRAM.ComputesWithin program
        ([(p : ℤ),(2^(2*b) : ℤ),(2^(4*b) : ℤ),((γ : ZMod p).val : ℤ),((α : ZMod p).val : ℤ)] ++
          qs.map Int.ofNat)
        [(x : ℤ)] (K * (2 : ℝ)^b * (p.size + 1)^e) C d := by sorry
end AntStatements.Ch11

/-! See Shoup, *A Computational Introduction to Number Theory and Algebra* (2008), PDF p. 356.

-/
