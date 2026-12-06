/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch12.Exercise_12_6_2_PrimePower
public import Mathlib.Data.Int.GCD
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch2.Proposition_2_8_1
public import Mathlib.Data.ZMod.Units
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

/-!
# Hensel lifting chain for square roots modulo `p ^ e`

Source (Shoup, §12.5.2, `Exercise 12.6.1`): for an odd prime `p`, an integer `b` with
`b ^ 2 ≡ a (mod p)`, the lifting step of `Exercise 12.6.2` is repeated. From a root `c` modulo
`p ^ f` it produces a root modulo `p ^ (f + 1)` of the form `c + p ^ f * h`, where `h` solves the
linear congruence `2 * c * p ^ f * h ≡ a - c ^ 2 (mod p ^ (f + 1))`.

This module owns the concrete chain `henselSqrtChain p a b hp hodd ha hb hroot : ℕ → ℤ`, with
`c 0 = b` and `c (i + 1) = c i + p ^ (i + 1) * r i`, where `r i` is the least nonnegative
representative of a solution class of the linear congruence at level `i + 1`; together with its
specification, range, and compatibility API. The source-facing exercise entry remains in
`Ch12.Exercise_12_6_1`; this module must never import it.

Statements only; every proof body is `:= sorry`.
-/

@[expose] public section

open ZMod

namespace ZMod

/-- Existence of a bounded concrete lifting representative at level `p ^ (f + 1)`: for an odd
prime `p`, `f ≥ 1`, `p ∤ c`, and `c ^ 2 ≡ a (mod p ^ f)`, the reduction of a solution `h` of
the linear congruence (12.8) gives `n < p ^ (f + 1)` such that `n` solves (12.8). -/
theorem henselLiftRep_exists {p f : ℕ} (hp : p.Prime) (hodd : p ≠ 2) (hf : 1 ≤ f) {a c : ℤ}
    (hc : ¬ (p : ℤ) ∣ c) (hroot : c ^ 2 ≡ a [ZMOD p ^ f]) :
    ∃ n : ℕ, n < p ^ (f + 1) ∧ IsSqrtLiftParam p f a c (n : ℤ) :=
  sorry

/-- Solve the reduced linear congruence using the extended Euclidean algorithm. -/
def henselCorrection (p f : ℕ) (a b : ℤ) : ℕ :=
  let rhs := (a - b ^ 2) / (p : ℤ) ^ f
  let inverse := Int.gcdA (2 * b) (p : ℤ)
  (rhs * inverse % (p : ℤ)).toNat

def henselLiftResidue (p f : ℕ) (hp : p.Prime) (hodd : p ≠ 2) (hf : 1 ≤ f)
    (a c : ℤ) (hc : ¬ (p : ℤ) ∣ c) (hroot : c ^ 2 ≡ a [ZMOD p ^ f]) : ℕ :=
  henselCorrection p f a c

theorem henselCorrection_lt (p f : ℕ) (hp : p.Prime) (a b : ℤ) :
    henselCorrection p f a b < p := by sorry

/-- Specification of the chosen lifting parameter: under the source hypotheses,
`henselLiftResidue p f hp hodd hf a c hc hroot` satisfies the integer linear congruence
`2 * c * p ^ f * h ≡ a - c ^ 2 (mod p ^ (f + 1))`. -/
theorem henselLiftResidue_spec {p f : ℕ} (hp : p.Prime) (hodd : p ≠ 2) (hf : 1 ≤ f)
    (a c : ℤ) (hc : ¬ (p : ℤ) ∣ c) (hroot : c ^ 2 ≡ a [ZMOD p ^ f]) :
    IsSqrtLiftParam p f a c (henselLiftResidue p f hp hodd hf a c hc hroot : ℤ) :=
  sorry

/-- The chosen lifting parameter is bounded above by `p ^ (f + 1)`. -/
theorem henselLiftResidue_lt {p f : ℕ} (hp : p.Prime) (hodd : p ≠ 2) (hf : 1 ≤ f)
    (a c : ℤ) (hc : ¬ (p : ℤ) ∣ c) (hroot : c ^ 2 ≡ a [ZMOD p ^ f]) :
    henselLiftResidue p f hp hodd hf a c hc hroot < p ^ (f + 1) :=
  sorry

/-- The chain values are units modulo `p`: every term is nondivisible by `p`. -/
def henselSqrtUnit (p : ℕ) (_i : ℕ) (c : ℤ) : Prop :=
  ¬ (p : ℤ) ∣ c

/-- The concrete Hensel lifting sequence starting from the square root `b` of `a` modulo `p`:
`c 0 = b` and `c (i + 1) = c i + p ^ (i + 1) * r i`, where `r i` is the chosen lifting parameter
at level `i + 1`. The chain is plain integer data; its root and unit invariants are companion
theorems, so no proof placeholder enters the computational data. -/
noncomputable def henselSqrtChain (p : ℕ) (a b : ℤ)
    (hp : p.Prime) (hodd : p ≠ 2) (ha : ¬ (p : ℤ) ∣ a) (hb : ¬ (p : ℤ) ∣ b)
    (hroot : IsSquareRoot p b a) : ℕ → ℤ
  | 0 => b
  | (i + 1) =>
    henselSqrtChain p a b hp hodd ha hb hroot i + (p : ℤ) ^ (i + 1) *
      (henselLiftResidue p (i + 1) hp hodd (by omega) a
        (henselSqrtChain p a b hp hodd ha hb hroot i) (by sorry) (by sorry) : ℤ)

/-- The first term of the lifting chain is the supplied root `b`. -/
theorem henselSqrtChain_zero (p : ℕ) (a b : ℤ)
    (hp : p.Prime) (hodd : p ≠ 2) (ha : ¬ (p : ℤ) ∣ a) (hb : ¬ (p : ℤ) ∣ b)
    (hroot : IsSquareRoot p b a) :
    henselSqrtChain p a b hp hodd ha hb hroot 0 = b :=
  sorry

/-- The lifting step of the chain: the next term is `c + p ^ (i + 1) * r`, where `r` is the chosen
lifting parameter at level `i + 1`. -/
theorem henselSqrtChain_succ {p : ℕ} (hp : p.Prime) (hodd : p ≠ 2) {a b : ℤ}
    (ha : ¬ (p : ℤ) ∣ a) (hb : ¬ (p : ℤ) ∣ b) (hroot : IsSquareRoot p b a) (i : ℕ) :
    henselSqrtChain p a b hp hodd ha hb hroot (i + 1) =
      henselSqrtChain p a b hp hodd ha hb hroot i + (p : ℤ) ^ (i + 1) *
        (henselLiftResidue p (i + 1) hp hodd (by omega) a
          (henselSqrtChain p a b hp hodd ha hb hroot i) (by sorry) (by sorry) : ℤ) :=
  sorry

/-- Root invariant of the chain: the term at level `i` is a square root of `a` modulo
`p ^ (i + 1)`. -/
theorem henselSqrtChain_root {p : ℕ} (hp : p.Prime) (hodd : p ≠ 2) {a b : ℤ}
    (ha : ¬ (p : ℤ) ∣ a) (hb : ¬ (p : ℤ) ∣ b) (hroot : IsSquareRoot p b a) (i : ℕ) :
    IsSquareRoot (p ^ (i + 1)) (henselSqrtChain p a b hp hodd ha hb hroot i) a :=
  sorry

/-- Integer congruence form of the root invariant: `(c i) ^ 2 ≡ a (mod p ^ (i + 1))`. -/
theorem henselSqrtChain_modEq {p : ℕ} (hp : p.Prime) (hodd : p ≠ 2) {a b : ℤ}
    (ha : ¬ (p : ℤ) ∣ a) (hb : ¬ (p : ℤ) ∣ b) (hroot : IsSquareRoot p b a) (i : ℕ) :
    henselSqrtChain p a b hp hodd ha hb hroot i ^ 2 ≡ a [ZMOD p ^ (i + 1)] :=
  sorry

/-- Each term of the chain is nondivisible by `p`: a square root of `a` modulo `p ^ (i + 1)` with
`a` a unit modulo `p` is a unit modulo `p`; this keeps the lifting step applicable at every
level. -/
theorem henselSqrtChain_unit {p : ℕ} (hp : p.Prime) (hodd : p ≠ 2) {a b : ℤ}
    (ha : ¬ (p : ℤ) ∣ a) (hb : ¬ (p : ℤ) ∣ b) (hroot : IsSquareRoot p b a) (i : ℕ) :
    henselSqrtUnit p i (henselSqrtChain p a b hp hodd ha hb hroot i) :=
  sorry

/-- Compatibility of consecutive chain terms: the next root reduces to the current one modulo
`p ^ (i + 1)`. -/
theorem henselSqrtChain_agrees {p : ℕ} (hp : p.Prime) (hodd : p ≠ 2) {a b : ℤ}
    (ha : ¬ (p : ℤ) ∣ a) (hb : ¬ (p : ℤ) ∣ b) (hroot : IsSquareRoot p b a) (i : ℕ) :
    henselSqrtChain p a b hp hodd ha hb hroot i ≡
        henselSqrtChain p a b hp hodd ha hb hroot (i + 1) [ZMOD p ^ (i + 1)] :=
  sorry

/-- Root-class stability: every term of the chain is congruent to the initial root `b` modulo
`p`, so the lifted root belongs to the same square class as the supplied root. -/
theorem henselSqrtChain_eq {p : ℕ} (hp : p.Prime) (hodd : p ≠ 2) {a b : ℤ}
    (ha : ¬ (p : ℤ) ∣ a) (hb : ¬ (p : ℤ) ∣ b) (hroot : IsSquareRoot p b a) (i : ℕ) :
    henselSqrtChain p a b hp hodd ha hb hroot i ≡ b [ZMOD p] :=
  sorry

/-- `ZMod` view of the chain: the class of the term at level `i` in `ZMod (p ^ (i + 1))` is a
square root of `a`. -/
theorem henselSqrtChain_zmod {p : ℕ} (hp : p.Prime) (hodd : p ≠ 2) {a b : ℤ}
    (ha : ¬ (p : ℤ) ∣ a) (hb : ¬ (p : ℤ) ∣ b) (hroot : IsSquareRoot p b a) (i : ℕ) :
    ((henselSqrtChain p a b hp hodd ha hb hroot i : ℤ) : ZMod (p ^ (i + 1))) ^ 2 =
      (a : ZMod (p ^ (i + 1))) :=
  sorry

/-- The chain's step parameter satisfies the source's integer linear congruence (12.8) at every
level `i + 1`. -/
theorem henselSqrtChain_stepParam {p : ℕ} (hp : p.Prime) (hodd : p ≠ 2) {a b : ℤ}
    (ha : ¬ (p : ℤ) ∣ a) (hb : ¬ (p : ℤ) ∣ b) (hroot : IsSquareRoot p b a) (i : ℕ) :
    IsSqrtLiftParam p (i + 1) a (henselSqrtChain p a b hp hodd ha hb hroot i)
      (henselLiftResidue p (i + 1) hp hodd (by omega) a
        (henselSqrtChain p a b hp hodd ha hb hroot i) (by sorry) (by sorry) : ℤ) :=
  sorry

end ZMod
