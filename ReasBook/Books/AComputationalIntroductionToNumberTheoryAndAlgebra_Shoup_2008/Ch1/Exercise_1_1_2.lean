/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.NumberTheory.PrimeFactorBound

/-!
# Exercise 1.1.2: a prime factor at most the square root

The source asks: let `n` be a composite integer; show that there exists a prime `p` dividing `n`
with `p ≤ n^{1/2}`. The book defines `n` to be composite when `n > 1` and `n` is not prime, and
declares that whenever it speaks of a prime or composite number it means a positive integer, so the
carrier is `ℕ` and the composite hypothesis is spelled out as `2 ≤ n` and `¬ n.Prime`.

The bound `n^{1/2}` is rendered by the canonical integer square root `n.sqrt`. The real-analytic
form `√(n : ℝ)` recovers the printed wording and is offered as a companion, the two being
equivalent because `p ≤ n.sqrt ↔ (p : ℝ) ≤ √(n : ℝ)` for `p : ℕ`. The witness in the companion
statements is the smallest prime factor `n.minFac`, bounded using `Nat.le_sqrt'`.

The statements live in `ReasLib.NumberTheory.PrimeFactorBound`; this file records only the source
entry points.
-/

/- Exercise 1.1.2: if `n` is a composite integer, then there is a prime `p` dividing `n` with
`p ≤ n^{1/2}`, stated with the integer square root `n.sqrt`. -/
#check (Nat.exists_prime_dvd_le_sqrt :
  ∀ {n : ℕ}, 2 ≤ n → ¬ n.Prime → ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ p ≤ n.sqrt)

/-! The smallest prime factor `n.minFac` realizes the bound of Exercise 1.1.2. -/
#check (Nat.minFac_le_sqrt : ∀ {n : ℕ}, 2 ≤ n → ¬ n.Prime → n.minFac ≤ n.sqrt)

/-! The printed real form of Exercise 1.1.2, with `p ≤ n^{1/2}` read as `(p : ℝ) ≤ √(n : ℝ)`. -/
#check (Nat.exists_prime_dvd_le_sqrt_real :
  ∀ {n : ℕ}, 2 ≤ n → ¬ n.Prime → ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ (p : ℝ) ≤ √(n : ℝ))
