/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch5.Theorem_5_8_2_PrimeCount
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch5.Theorem_5_6_1_LogarithmicIntegral
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Nat.Totient

/-!
# Exercise 5.8.2: almost-equidistribution of primes in short arithmetic progressions under
Conjecture 5.22

Shoup, *A Computational Introduction to Number Theory and Algebra*, §5.5.4 ("Primes in arithmetic
progressions"), Exercise 5.24 (item label "Exercise 5.8.2"): assuming Conjecture 5.22 (formalized
as `Nat.primesInAP_error_bound` in `Ch5.Conjecture_5_8_1`), for all `0 < α < 1/2` and
`0 < ε < 1` there is `x₀` such that for all `x` with `x > x₀` and `x ≥ 2`, all `d` with
`2 ≤ d ≤ x^α`, and all `a` coprime to `d`, the count `π(x; d, a)` of primes `p ≤ x` with
`p ≡ a (mod d)` lies between
`(1 − ε) li(x) / φ(d)` and `(1 + ε) li(x) / φ(d)`.

As in `Ch5.Conjecture_5_8_1` and `Ch5.Exercise_5_8_3`, the conjecture is passed as an explicit
hypothesis `h` (never an `axiom`), `π(x; d, a)` is `Nat.primesInAP`, `li` is
`Nat.logarithmicIntegral`, and `φ` is `Nat.totient`. The source's `a, d ∈ ℤ` are realized on the
chapter's canonical `ℕ`-residue surface, with the integer-residue reading recovered by the
`Int.ModEq` companion.
-/

namespace Nat

@[expose] public section

/-- Exercise 5.8.2 (Shoup, Exercise 5.24, §5.5.4): assuming Conjecture 5.22 — the error bound
`|π(x; d, a) − li(x)/φ(d)| ≤ x^{1/2} (log x + 2 log d)` supplied as the explicit hypothesis `h` —
for every `0 < α < 1/2` and `0 < ε < 1` there is `x₀` such that for all `x` with `x > x₀` and
`x ≥ 2`, all `d` with `2 ≤ d ≤ x^α`, and all `a` coprime to `d`, the number `π(x; d, a)` of primes
`p ≤ x` with `p ≡ a (mod d)` satisfies `(1 − ε) li(x)/φ(d) ≤ π(x; d, a) ≤ (1 + ε) li(x)/φ(d)`. -/
theorem primesInAP_eventually_near_logarithmicIntegral_div_totient
    (h : ∀ x : ℝ, 2 ≤ x → ∀ d a : ℕ, 2 ≤ d → a.Coprime d →
      |(primesInAP x d a : ℝ) - logarithmicIntegral x / (d.totient : ℝ)| ≤
        Real.sqrt x * (Real.log x + 2 * Real.log (d : ℝ)))
    (α ε : ℝ) (hα : 0 < α) (hα' : α < 1 / 2) (hε : 0 < ε) (hε' : ε < 1) :
    ∃ x₀ : ℝ, ∀ x : ℝ, x₀ < x → 2 ≤ x → ∀ d : ℕ, 2 ≤ d → (d : ℝ) ≤ x ^ α →
      ∀ a : ℕ, a.Coprime d →
        (1 - ε) * (logarithmicIntegral x / (d.totient : ℝ)) ≤ (primesInAP x d a : ℝ) ∧
          (primesInAP x d a : ℝ) ≤
            (1 + ε) * (logarithmicIntegral x / (d.totient : ℝ)) :=
  sorry

/-- Exercise 5.8.2 (Shoup, Exercise 5.24, §5.5.4), integer-residue reading: assuming Conjecture
5.22 as the explicit hypothesis `h`, for every `0 < α < 1/2` and `0 < ε < 1` there is `x₀` such
that for all `x` with `x > x₀` and `x ≥ 2`, all `d` with `2 ≤ d ≤ x^α`, and all integers `a`
coprime to `d`, the number of primes `p ≤ x` with `p ≡ a (mod d)` lies between
`(1 − ε) li(x)/φ(d)` and `(1 + ε) li(x)/φ(d)`. The side condition `x ≥ 2` makes the `d`-range
`2 ≤ d ≤ x^α` inhabited (`x^α ≥ 1`), so the bound is not vacuous. This restates the source's
`a ∈ ℤ` wording through `IsCoprime` and the residue `(a % d).toNat`, and is the integer companion of
`Nat.primesInAP_eventually_near_logarithmicIntegral_div_totient`. -/
theorem primesInAP_zmodEq_eventually_near_logarithmicIntegral_div_totient
    (h : ∀ x : ℝ, 2 ≤ x → ∀ d a : ℕ, 2 ≤ d → a.Coprime d →
      |(primesInAP x d a : ℝ) - logarithmicIntegral x / (d.totient : ℝ)| ≤
        Real.sqrt x * (Real.log x + 2 * Real.log (d : ℝ)))
    (α ε : ℝ) (hα : 0 < α) (hα' : α < 1 / 2) (hε : 0 < ε) (hε' : ε < 1) :
    ∃ x₀ : ℝ, ∀ x : ℝ, x₀ < x → 2 ≤ x → ∀ d : ℕ, 2 ≤ d → (d : ℝ) ≤ x ^ α →
      ∀ a : ℤ, IsCoprime a (d : ℤ) →
        (1 - ε) * (logarithmicIntegral x / (d.totient : ℝ)) ≤
            (primesInAP x d (a % (d : ℤ)).toNat : ℝ) ∧
          (primesInAP x d (a % (d : ℤ)).toNat : ℝ) ≤
            (1 + ε) * (logarithmicIntegral x / (d.totient : ℝ)) :=
  sorry

end

end Nat
