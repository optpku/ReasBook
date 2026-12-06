/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.NumberTheory.ZMod.QthPowerResidue

/-!
# Exercise 12.6.11 (source Exercise 12.11): deciding `q`-th power residues

Source (Shoup, §12.6, EXERCISE 12.11): design and analyze an efficient, deterministic algorithm
that takes as input primes `p` and `q` with `q ∣ (p - 1)` and an element
`α ∈ Z_p^* = (ZMod p)ˣ`, and determines whether or not `α ∈ (Z_p^*)^q`.

The group `Z_p^*` is `(ZMod p)ˣ` and its `q`-th power image `(Z_p^*)^q` is the subgroup
`ZMod.qthPowerRange p q`, the range of the `q`-th power endomorphism. The efficient deterministic
procedure is `ZMod.qthPowerResidueFast p q`, which raises `α` to `(p - 1) / q` by binary
exponentiation and compares the result with `1`; the correctness theorem
`ZMod.qthPowerResidueFast_eq_true_iff_mem_qthPowerRange` states that it accepts `α` exactly when
`α ∈ (Z_p^*)^q`, the criterion `ZMod.qthPowerResidueFast_eq_true_iff` records the exponent test,
and `ZMod.qthPowerFastWork` the `Nat.size ((p - 1) / q) + 1` group multiplications it performs.
-/

@[expose] public section

/- Exercise 12.6.11 -/
#check (ZMod.qthPowerResidueFast : (p q : ℕ) → [DecidableEq (ZMod p)ˣ] → (ZMod p)ˣ → Bool)
#check (ZMod.qthPowerResidueFast_eq_true_iff :
  ∀ (p q : ℕ) [DecidableEq (ZMod p)ˣ] (α : (ZMod p)ˣ),
    ZMod.qthPowerResidueFast p q α = true ↔ α ^ ((p - 1) / q) = 1)
#check (ZMod.qthPowerResidueFast_eq_true_iff_mem_qthPowerRange :
  ∀ (p q : ℕ) [Fact p.Prime] [Fact q.Prime], q ∣ p - 1 → ∀ α : (ZMod p)ˣ,
    ZMod.qthPowerResidueFast p q α = true ↔ α ∈ ZMod.qthPowerRange p q)
#check (ZMod.qthPowerFastWork : ℕ → ℕ → ℕ)
#check (ZMod.qthPowerRange : (n q : ℕ) → Subgroup (ZMod n)ˣ)

/-- The binary-power test uses logarithmically many group operations. -/
public theorem qthPowerResidue_group_operations (p q : ℕ) (hp : p.Prime) (hq : q.Prime)
    (hdvd : q ∣ p - 1) : ZMod.qthPowerFastWork p q ≤ 2 * Nat.size p + 1 := by sorry
