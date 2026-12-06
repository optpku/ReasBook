/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch12.Exercise_12_6_1_HenselLift

/-!
# Exercise 12.6.1: Hensel lifting of a square root modulo a prime power

Source (Shoup, §12.5.2 "Prime-power modulus"): let `p` be an odd prime, let `a` be an integer
relatively prime to `p`, and let `e > 1`. Then `a` is a quadratic residue modulo `p ^ e` if and
only if it is a quadratic residue modulo `p`. Given `b` with `b ^ 2 ≡ a (mod p)`, the Hensel
lifting step of `Exercise 12.6.2` is iterated from `f = 1` to `f = e - 1` to compute a square
root of `a` modulo `p ^ e`.

The concrete lifting chain and its companion API live in the sibling module
`Ch12.Exercise_12_6_1_HenselLift` (owner `ZMod.henselSqrtChain`). The statements below are the
source-facing clauses: the residue criterion, the root property and root-class stability of the
computed chain entry, and the iterated root construction.

Statements only; every proof body is `:= sorry`.
-/

open ZMod

@[expose] public section

/-- Exercise 12.6.1 (1): for an odd prime `p`, `e > 1`, and `a` not divisible by `p`, `a` is a
quadratic residue modulo `p ^ e` if and only if it is a quadratic residue modulo `p`. -/
theorem exercise_12_6_1_residue_iff (p e : ℕ) (a : ℤ) (hp : p.Prime) (hodd : p ≠ 2)
    (he : 1 < e) (ha : ¬ (p : ℤ) ∣ a) :
    QuadraticResidue (p ^ e) a ↔ QuadraticResidue p a :=
  sorry

/-- Exercise 12.6.1 (2): under the source hypotheses, the chain entry
`henselSqrtChain p a b hp hodd ha hb hroot (e - 1)` is a square root of `a` modulo `p ^ e` obtained
by iterating Hensel lifting from the given root `b` modulo `p`. -/
theorem exercise_12_6_1_chain_root (p e : ℕ) (a b : ℤ) (hp : p.Prime) (hodd : p ≠ 2)
    (he : 1 < e) (ha : ¬ (p : ℤ) ∣ a) (hb : ¬ (p : ℤ) ∣ b) (hroot : IsSquareRoot p b a) :
    IsSquareRoot (p ^ e) (henselSqrtChain p a b hp hodd ha hb hroot (e - 1)) a :=
  sorry

/-- Exercise 12.6.1 (3): the lifted chain entry reduces to the supplied root `b` modulo `p`, so
it lies in the same square-root class as `b`. -/
theorem exercise_12_6_1_chain_eq (p e : ℕ) (a b : ℤ) (hp : p.Prime) (hodd : p ≠ 2)
    (he : 1 < e) (ha : ¬ (p : ℤ) ∣ a) (hb : ¬ (p : ℤ) ∣ b) (hroot : IsSquareRoot p b a) :
    henselSqrtChain p a b hp hodd ha hb hroot (e - 1) ≡ b [ZMOD p] :=
  sorry

/-- Exercise 12.6.1 (4): for an odd prime `p`, `e > 1`, `p ∤ a`, and an integer `b` with
`b ^ 2 ≡ a (mod p)`, iterating the lifting step yields a square root `c` of `a` modulo `p ^ e`
which is itself a square root of `a` modulo `p` and congruent to `b` modulo `p`. -/
theorem exercise_12_6_1_iterate (p e : ℕ) (a b : ℤ) (hp : p.Prime) (hodd : p ≠ 2) (he : 1 < e)
    (ha : ¬ (p : ℤ) ∣ a) (hb : ¬ (p : ℤ) ∣ b) (hroot : IsSquareRoot p b a) :
    ∃ c : ℤ, IsSquareRoot (p ^ e) c a ∧ IsSquareRoot p c a ∧ c ≡ b [ZMOD p] :=
  sorry

/-- The deterministic chain returns a root in the initial residue class. -/
theorem exercise_12_6_1_computable_lift (p e : ℕ) (a b : ℤ) (hp : p.Prime) (hodd : p ≠ 2)
    (he : 1 < e) (ha : ¬ (p : ℤ) ∣ a) (hb : ¬ (p : ℤ) ∣ b) (hroot : IsSquareRoot p b a) :
    let c := henselSqrtChain p a b hp hodd ha hb hroot (e - 1)
    IsSquareRoot (p ^ e) c a ∧ c ≡ b [ZMOD (p : ℤ)] := by sorry


end
