/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch15.Exercise_15_3_1_InputModel
public import Mathlib.Data.Nat.Factorization.Basic
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch15.Remark_15_3_1
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch15.SourceSEFCosets
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.IntRAM

/-!
# Exercise 15.3.1: the §15.3 standing assumptions for the SEF factoring algorithm

Shoup, §15.3 *An algorithm for factoring integers*, opening paragraph. Let `n > 1` be the integer
we want to factor; the algorithm makes four simplifying assumptions: `n` is odd (one pulls out any
factors of `2` in pre-processing), `n` is not a perfect power `a ^ b` with `a > 1`, `b > 1` (one
partially factors using the Exercise 3.31 algorithm), `n` is not prime (checked by the Miller–Rabin
test of §10.2), and `n` is divisible by no prime up to a smoothness parameter `y` (ensured by
trial division, whose pre-computation cost is dominated by the algorithm's). Under these assumptions
prime factorization of `n` has the displayed shape `n = q₁ ^ f₁ ⋯ q_w ^ f_w` with `w > 1`, distinct
odd primes `qᵢ > y`, and positive exponents `fᵢ` (formalized in Remark 15.3.1).

The reusable owner `Ch15.IsFactorInput n y` and its projection/assembly companions live in the
foundation module `Ch15.Exercise_15_3_1_InputModel`. This file records the labelled source-facing
entry `isFactorInput_iff_spec`, the four-clause normal form of the standing assumptions, and the
trial-division pre-processing fact `dvd_two_of_not_odd`. The per-clause projection lemmas are
owned by the foundation module. The displayed factorization shape `n = q₁ ^ f₁ ⋯ q_w ^ f_w` is owned
atomically by Remark 15.3.1 (`remark_15_3_1_width`, `remark_15_3_1_support`,
`remark_15_3_1_reconstruction`) and is only checked here, not redefined.
-/

public section

namespace Ch15

/-- Exercise 15.3.1: the §15.3 standing assumptions on the integer `n > 1` to be factored and the
smoothness parameter `y` — `n` odd, `n` not a perfect power, `n` not prime, and `n` divisible by no
prime up to `y` — are exactly the conjunctive definition of `Ch15.IsFactorInput n y` (owned in
`Ch15.Exercise_15_3_1_InputModel`). -/
theorem isFactorInput_iff_spec (n y : ℕ) :
    IsFactorInput n y ↔
      1 < n ∧ Odd n ∧ ¬ Nat.IsPerfectPower n ∧ ¬ Nat.Prime n ∧
        (∀ p, Nat.Prime p → p ≤ y → ¬ p ∣ n) :=
  sorry

/-- Trial-division pre-processing fact: a non-odd `n` is divisible by `2`. This is the concrete
divisibility behind the source's "we can always pull out any factors of `2`" step that reduces a
general `n` to the odd case; it is a helper, not part of the standing-assumption bundle. -/
theorem dvd_two_of_not_odd {n : ℕ} (h : ¬ Odd n) : 2 ∣ n :=
  sorry

-- Canonical owners reused by this item (checked, not redefined).
#check @Odd
#check @Nat.Prime
#check @Nat.IsPerfectPower
#check @Nat.Coprime
#check @Nat.Prime.coprime_iff_not_dvd
#check @Ch15.IsFactorInput
#check @isFactorInput_iff
#check @isFactorInput_gt_one
#check @isFactorInput_odd
#check @isFactorInput_notPerfectPower
#check @isFactorInput_notPrime
#check @isFactorInput_yRough
#check @isFactorInput_of
#check @Ch15.dvd_two_of_not_odd
#check @Ch15.remark_15_3_1_width
#check @Ch15.remark_15_3_1_support
#check @Ch15.remark_15_3_1_reconstruction

end Ch15

public section
namespace Ch15
open AntStatements.Ch15

/-- A preprocessing exit records an actual factor, a perfect-power witness, primality, or an admissible input. -/
def SEFPreprocessingResult (n y : ℕ) (out : List ℤ) : Prop :=
  (∃ e odd : ℕ, 0 < e ∧ Odd odd ∧ n = 2 ^ e * odd ∧ out = [0, e, odd]) ∨
  (∃ a e : ℕ, 1 < a ∧ 1 < e ∧ n = a ^ e ∧ out = [1, a, e]) ∨
  (Nat.Prime n ∧ out = [2]) ∨
  (∃ p : ℕ, p.Prime ∧ p ≤ y ∧ p < n ∧ p ∣ n ∧ out = [3, p]) ∨
  (IsFactorInput n y ∧ out = [4])

/-- Removing powers of two, detecting perfect powers and primality, and testing primes up to y
cost at most (k+1) times a polynomial in the input bit length. -/
theorem sef_preprocessing_actual_program :
    ∃ code : ANTLocal.IntRAM.Program, ∃ C d K e : ℕ, 0 < C ∧ 0 < K ∧
      ∀ (n y : ℕ), 1 < n → 2 ≤ y → y ≤ n →
      ∃ out : List ℤ, SEFPreprocessingResult n y out ∧
        ANTLocal.IntRAM.ComputesWithin code [(n : ℤ), (y : ℤ)] out
          (K * ((sourceSEFFactorBase y).card + 1) * (n.size + 1)^e) C d := by sorry

theorem sef_preprocessing_cost_dominated (y : ℕ) (hy : 2 ≤ y) (σ : ℝ)
    (hσ : 0 < σ) (hσ' : σ ≤ 1) :
    let k : ℝ := (sourceSEFFactorBase y).card
    k + 1 ≤ 2 * (σ⁻¹ * k^2 + k^3) := by sorry

end Ch15
end
