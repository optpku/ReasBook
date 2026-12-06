/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch12.Exercise_12_6_2_PrimePower

/-!
# Exercise 12.6.3 (Shoup, §12.5.2, prime-power modulus): the lifting congruence (12.8)

Source (Shoup, §12.5.2, display (12.8)): to lift a square root `b` of `a` modulo `p ^ f` to a root
`b + p ^ f * h` modulo `p ^ (f + 1)`, one wants an integer `h` satisfying the linear congruence
`2 * b * p ^ f * h ≡ a - b ^ 2 (mod p ^ (f + 1))`.

The congruence (12.8) is owned by `ZMod.IsSqrtLiftParam`, and the lifted root class
`c = b + p ^ f * h` by `ZMod.liftSqrtModPrimePower`, both in the sibling foundation module
`Ch12.Exercise_12_6_2_PrimePower`. The entries below are the source-facing statements that such an
`h` exists in the source setup, that it is unique modulo `p`, and that it yields a square root of
`a` modulo `p ^ (f + 1)`. The equivalence between the lifted-root congruence and (12.8) is owned
by the sibling item `Ch12.Exercise_12_6_2`, which this file does not import, so it is not
restated here; the lifted-root clause `b + p ^ f * h` below is exactly the integer underlying
`ZMod.liftSqrtModPrimePower`, so the integer congruence clause is its `_modEq` form.

Statements only; every proof body is `:= sorry`.
-/

open ZMod

@[expose] public section

/-- Exercise 12.6.3: in the source setup (odd prime `p`, `f ≥ 1`, `p ∤ b`, and `b ^ 2 ≡ a` modulo
`p ^ f`) there is an integer `h` satisfying the linear congruence (12.8)
`2 * b * p ^ f * h ≡ a - b ^ 2 (mod p ^ (f + 1))`, and the lifted integer `b + p ^ f * h` is a
square root of `a` modulo `p ^ (f + 1)`. The hypotheses `hp`, `hf`, `hodd` are the source setup
(an odd prime `p` with `f ≥ 1`); `hp` and `hodd` are kept as source assumptions. -/
theorem exercise_12_6_3 (p f : ℕ) (hp : p.Prime) (hf : 1 ≤ f) (hodd : p ≠ 2) (a b : ℤ)
    (hb : ¬ (p : ℤ) ∣ b) (hroot : b ^ 2 ≡ a [ZMOD p ^ f]) :
    ∃ h : ℤ, IsSqrtLiftParam p f a b h ∧
      (b + (p : ℤ) ^ f * h) ^ 2 ≡ a [ZMOD p ^ (f + 1)] :=
  sorry

/-- Exercise 12.6.3 (2): uniqueness modulo `p` of the solution `h` of the linear congruence (12.8)
in the source setup: the gcd of the coefficients with `p ^ (f + 1)` is `p ^ f`, so `h` is
determined modulo `p`. This is the integer form of the foundation lemma
`ZMod.liftSqrtModPrimePower_unique`. The oddness and primality hypotheses belong to the source
setup and are kept even though the congruence-level uniqueness does not consume them. -/
theorem exercise_12_6_3_unique (p f : ℕ) (hp : p.Prime) (hf : 1 ≤ f) (hodd : p ≠ 2)
    (a b : ℤ) (hb : ¬ (p : ℤ) ∣ b) (hroot : b ^ 2 ≡ a [ZMOD p ^ f]) :
    ∃ h : ℤ, IsSqrtLiftParam p f a b h ∧
      ∀ h' : ℤ, IsSqrtLiftParam p f a b h' → h ≡ h' [ZMOD p] :=
  sorry
