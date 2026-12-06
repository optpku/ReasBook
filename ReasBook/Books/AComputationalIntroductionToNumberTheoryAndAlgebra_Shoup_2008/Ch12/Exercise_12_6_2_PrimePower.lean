/-
Authors: Yankun Wang
-/

module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Int.ModEq

/-!
# Hensel lifting of a modular square root from `ZMod (p ^ f)` to `ZMod (p ^ (f + 1))`

Source (Shoup, §12.5.2, item `Exercise 12.6.2`): from an integer `b` with
`b ^ 2 ≡ a (mod p ^ f)`, every integer solution has the form `c = b + p ^ f * h`,
and the root condition modulo `p ^ (f + 1)` reduces to the linear congruence
`2 * b * p ^ f * h ≡ a - b ^ 2 (mod p ^ (f + 1))`. Since `p` is odd and `p ∤ b`,
this linear congruence has a unique solution `h` modulo `p`.

This module owns the concrete lifted root class
`ZMod.liftSqrtModPrimePower p f b h`, together with its specification, integer
congruence form, and uniqueness of the lifted class modulo `p`. The source-facing
entry remains in `Ch12.Exercise_12_6_2`; this module must never import it.

Statements only; every proof body is `:= sorry`.
-/

@[expose] public section

namespace ZMod

/-- The source's linear congruence (12.8) for the lifting parameter `h`:
`2 * b * p ^ f * h ≡ a - b ^ 2 (mod p ^ (f + 1))`. -/
def IsSqrtLiftParam (p f : ℕ) (a b h : ℤ) : Prop :=
  2 * b * (p : ℤ) ^ f * h ≡ a - b ^ 2 [ZMOD p ^ (f + 1)]

/-- The lifted root `c = b + p ^ f * h` modulo `p ^ (f + 1)`: the source's
`ZMod` class of `b + p ^ f * h` in `ZMod (p ^ (f + 1))`. Concrete data built from the
integer root `b` and the lifting parameter `h`; no choice is involved. -/
def liftSqrtModPrimePower (p f : ℕ) (b h : ℤ) : ZMod (p ^ (f + 1)) :=
  (b : ZMod (p ^ (f + 1))) + (p : ZMod (p ^ (f + 1))) ^ f * (h : ZMod (p ^ (f + 1)))

/-- Defining equation of the lifted root: `liftSqrtModPrimePower p f b h` is the class of
`b + p ^ f * h` modulo `p ^ (f + 1)`. -/
theorem liftSqrtModPrimePower_def (p f : ℕ) (b h : ℤ) :
    liftSqrtModPrimePower p f b h
      = (b : ZMod (p ^ (f + 1)))
          + (p : ZMod (p ^ (f + 1))) ^ f * (h : ZMod (p ^ (f + 1))) :=
  rfl

/-- The lifted root is a square root of `a` modulo `p ^ (f + 1)` when `h` solves the source's
linear congruence (12.8), `2 * b * p ^ f * h ≡ a - b ^ 2 (mod p ^ (f + 1))`; i.e.
`(b + p ^ f * h) ^ 2 = a` in `ZMod (p ^ (f + 1))`. -/
theorem liftSqrtModPrimePower_spec {p f : ℕ} (hp : 1 ≤ f) {a b h : ℤ}
    (hlin : IsSqrtLiftParam p f a b h) :
    (liftSqrtModPrimePower p f b h) ^ 2 = (a : ZMod (p ^ (f + 1))) :=
  sorry

/-- Integer form of the lifted root condition: under the linear congruence (12.8), the integer
`b + p ^ f * h` satisfies `(b + p ^ f * h) ^ 2 ≡ a (mod p ^ (f + 1))`. -/
theorem liftSqrtModPrimePower_modEq {p f : ℕ} (hp : 1 ≤ f) {a b h : ℤ}
    (hlin : IsSqrtLiftParam p f a b h) :
    (b + (p : ℤ) ^ f * h) ^ 2 ≡ a [ZMOD p ^ (f + 1)] :=
  sorry

/-- Uniqueness of the lifted parameter: for an odd prime `p` with `p ∤ 2 * b`, two solutions `h`
and `h'` of the source's linear congruence (12.8) are equal modulo `p`. -/
theorem liftSqrtModPrimePower_unique {p f : ℕ} (hp : 1 ≤ f) {a b h h' : ℤ}
    (hprime : p.Prime) (hodd : p ≠ 2) (hb : ¬ (p : ℤ) ∣ 2 * b)
    (hh : IsSqrtLiftParam p f a b h) (hh' : IsSqrtLiftParam p f a b h') :
    h ≡ h' [ZMOD p] :=
  sorry

end ZMod

namespace ZMod

/-- Solvability of the source's linear congruence (12.8): for an odd prime `p`, `f ≥ 1`,
`p ∤ b`, and `b ^ 2 ≡ a (mod p ^ f)`, there is an integer `h` with
`2 * b * p ^ f * h ≡ a - b ^ 2 (mod p ^ (f + 1))`. -/
theorem exists_isSqrtLiftParam {p f : ℕ} (hp : p.Prime) (hf : 1 ≤ f) {a b : ℤ}
    (hb : ¬ (p : ℤ) ∣ b) (hroot : b ^ 2 ≡ a [ZMOD p ^ f]) :
    ∃ h : ℤ, IsSqrtLiftParam p f a b h :=
  sorry

/-- The divisibility step of the source: `b ^ 2 ≡ a (mod p ^ f)` gives
`p ^ f ∣ a - b ^ 2`. -/
theorem primePower_dvd_sub_of_sq_modEq {p f : ℕ} {a b : ℤ}
    (hroot : b ^ 2 ≡ a [ZMOD p ^ f]) :
    (p : ℤ) ^ f ∣ a - b ^ 2 :=
  sorry

end ZMod
