/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch12.Exercise_12_6_2_PrimePower

/-!
# Exercise 12.6.2: Hensel lifting of square roots modulo prime powers

Source (Shoup, §12.5.2 "Prime-power modulus"): suppose `p` is an odd prime, `a` is coprime to
`p`, `f ≥ 1`, and an integer `b` with `b ^ 2 ≡ a (mod p ^ f)` has been computed. A root `c` of
`a` modulo `p ^ (f + 1)` is also a root modulo `p ^ f`, hence `c ≡ ± b (mod p ^ f)`; writing
`c = b + p ^ f * h` reduces the root condition to the linear congruence
`2 * b * p ^ f * h ≡ a - b ^ 2 (mod p ^ (f + 1))`, which has a unique solution `h` modulo `p`.

The concrete lifted root class and its companion API live in the sibling module
`Ch12.Exercise_12_6_2_PrimePower` (owner `ZMod.liftSqrtModPrimePower`). The statements below are
the source-facing clauses, and the labeled entry states the source's existence and uniqueness
of the lifting parameter `h` together with the lifted root.

Statements only; every proof body is `:= sorry`.
-/

open ZMod

@[expose] public section

/-- Exercise 12.6.2: for an odd prime `p`, `f ≥ 1`, `p ∤ b`, and integers `a`, `b` with
`b ^ 2 ≡ a (mod p ^ f)`, the linear congruence (12.8)
`2 * b * p ^ f * h ≡ a - b ^ 2 (mod p ^ (f + 1))` has a solution `h`, every two solutions agree
modulo `p`, and `b + p ^ f * h` is a square root of `a` modulo `p ^ (f + 1)`. -/
theorem exercise_12_6_2 (p f : ℕ) (hp : p.Prime) (hodd : p ≠ 2) (hf : 1 ≤ f) (a b : ℤ)
    (hb : ¬ (p : ℤ) ∣ b)
    (hroot : b ^ 2 ≡ a [ZMOD p ^ f]) :
    ∃ h : ℤ, IsSqrtLiftParam p f a b h ∧
      (∀ h' : ℤ, IsSqrtLiftParam p f a b h' → h' ≡ h [ZMOD p]) ∧
      (b + (p : ℤ) ^ f * h) ^ 2 ≡ a [ZMOD p ^ (f + 1)] :=
  sorry

/-- Exercise 12.6.2 (1): expansion of the lifted square. For `c = b + p ^ f * h` the cross term
is `p ^ (2 * f) * h ^ 2`; for an odd prime `p` it is divisible by `p ^ (f + 1)`, hence vanishes
modulo `p ^ (f + 1)`, and `c ^ 2 ≡ b ^ 2 + 2 * b * p ^ f * h (mod p ^ (f + 1))`. -/
theorem exercise_12_6_2_expansion (p f : ℕ) (hodd : p ≠ 2) (hf : 1 ≤ f) (b h : ℤ) :
    (b + (p : ℤ) ^ f * h) ^ 2 ≡ b ^ 2 + 2 * b * (p : ℤ) ^ f * h [ZMOD p ^ (f + 1)] :=
  sorry

/-- Exercise 12.6.2 (2): equation (12.8). With `c = b + p ^ f * h`, the congruence
`c ^ 2 ≡ a (mod p ^ (f + 1))` is equivalent to the linear congruence
`2 * b * p ^ f * h ≡ a - b ^ 2 (mod p ^ (f + 1))`. -/
theorem exercise_12_6_2_linCongr (p f : ℕ) (hf : 1 ≤ f) (a b h : ℤ) :
    (b + (p : ℤ) ^ f * h) ^ 2 ≡ a [ZMOD p ^ (f + 1)]
      ↔ IsSqrtLiftParam p f a b h :=
  sorry

/-- Exercise 12.6.2 (3): for an odd prime `p`, `f ≥ 1`, and `b ^ 2 ≡ a (mod p ^ f)` with
`p ∤ b` (so `gcd(2 * b * p ^ f, p ^ (f + 1)) = p ^ f`), one has `p ^ f ∣ a - b ^ 2`. -/
theorem exercise_12_6_2_dvd_sub (p f : ℕ) (hp : p.Prime) (hodd : p ≠ 2) (hf : 1 ≤ f)
    (a b : ℤ) (hb : ¬ (p : ℤ) ∣ b)
    (hroot : b ^ 2 ≡ a [ZMOD p ^ f]) :
    (p : ℤ) ^ f ∣ a - b ^ 2 :=
  sorry

/-- Exercise 12.6.2 (4): for an odd prime `p`, `f ≥ 1`, and `b ^ 2 ≡ a (mod p ^ f)` with `p ∤ b`,
the linear congruence (12.8) has a unique solution `h` modulo `p`. -/
theorem exercise_12_6_2_exists_unique (p f : ℕ) (hp : p.Prime) (hodd : p ≠ 2) (hf : 1 ≤ f)
    (a b : ℤ) (hb : ¬ (p : ℤ) ∣ b)
    (hroot : b ^ 2 ≡ a [ZMOD p ^ f]) :
    ∃ h : ℤ, IsSqrtLiftParam p f a b h ∧
      ∀ h' : ℤ, IsSqrtLiftParam p f a b h' → h' ≡ h [ZMOD p] :=
  sorry

/-- Exercise 12.6.2 (5): a root modulo `p ^ (f + 1)` is a root modulo `p ^ f`, since
`p ^ f ∣ p ^ (f + 1)`. -/
theorem exercise_12_6_2_reduction (p f : ℕ) (a c : ℤ)
    (hc : c ^ 2 ≡ a [ZMOD p ^ (f + 1)]) :
    c ^ 2 ≡ a [ZMOD p ^ f] :=
  sorry

theorem exercise_12_6_2_reduced_root_sign (p f : ℕ) (hp : p.Prime) (hodd : p ≠ 2)
    (hf : 1 ≤ f) (a b c : ℤ) (hb : ¬ (p : ℤ) ∣ b)
    (hroot : b ^ 2 ≡ a [ZMOD (p : ℤ) ^ f])
    (hc : c ^ 2 ≡ a [ZMOD (p : ℤ) ^ (f + 1)]) :
    c ≡ b [ZMOD (p : ℤ) ^ f] ∨ c ≡ -b [ZMOD (p : ℤ) ^ f] := by sorry
