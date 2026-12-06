/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.Group.Hom.Basic
public import Mathlib.Data.Nat.Size
public import Mathlib.Data.ZMod.Units
public import Mathlib.RingTheory.ZMod.UnitsCyclic

/-!
# `q`-th power residues in the unit group of `ZMod n`

For a modulus `n` and an exponent `q`, the `q`-th power image `(ZMod n)ˣ ^ q` is the range
`ZMod.qthPowerRange n q` of the `q`-th power endomorphism of the unit group, i.e. the subgroup of
all `q`-th powers `γ ^ q`.

For a prime `p` and a prime `q` dividing `p - 1`, a unit `α` of `ZMod p` is a `q`-th power exactly
when `α ^ ((p - 1) / q) = 1`. The deterministic procedure `ZMod.qthPowerResidueFast` decides this
criterion by a single modular exponentiation, and `ZMod.qthPowerFastWork` records the number of
group multiplications used by binary exponentiation, which is logarithmic in the exponent.
-/

@[expose] public section

namespace ZMod

/-- The subgroup `(ZMod n)ˣ ^ q` of `q`-th powers in the unit group modulo `n`, realized as the
range of the `q`-th power endomorphism `γ ↦ γ ^ q`. -/
def qthPowerRange (n q : ℕ) : Subgroup (ZMod n)ˣ :=
  (powMonoidHom q).range

/-- A unit `α` of `ZMod n` lies in `ZMod.qthPowerRange n q` exactly when it is the `q`-th power of
some unit. -/
theorem qthPowerRange_mem_iff (n q : ℕ) (x : (ZMod n)ˣ) :
    x ∈ qthPowerRange n q ↔ ∃ y : (ZMod n)ˣ, y ^ q = x :=
  sorry

/-- The deterministic `q`-th power residue test: accept the unit `α` of `ZMod p` exactly when
`α ^ ((p - 1) / q) = 1`, computed by binary exponentiation. -/
def qthPowerResidueFast (p q : ℕ) [DecidableEq (ZMod p)ˣ] (α : (ZMod p)ˣ) : Bool :=
  decide (α ^ ((p - 1) / q) = 1)

/-- Defining equation of the `q`-th power residue test: the computation is the comparison
`α ^ ((p - 1) / q) = 1`. -/
theorem qthPowerResidueFast_eq (p q : ℕ) [DecidableEq (ZMod p)ˣ] (α : (ZMod p)ˣ) :
    qthPowerResidueFast p q α = decide (α ^ ((p - 1) / q) = 1) :=
  rfl

/-- The `q`-th power residue test accepts a unit exactly when its `((p - 1) / q)`-th power is the
identity. -/
theorem qthPowerResidueFast_eq_true_iff (p q : ℕ) [DecidableEq (ZMod p)ˣ] (α : (ZMod p)ˣ) :
    qthPowerResidueFast p q α = true ↔ α ^ ((p - 1) / q) = 1 :=
  sorry

/-- For a prime `p` and a prime `q` dividing `p - 1`, the `q`-th power residue test accepts a unit
`α` of `ZMod p` exactly when `α` is a `q`-th power, i.e. lies in `ZMod.qthPowerRange p q`. -/
theorem qthPowerResidueFast_eq_true_iff_mem_qthPowerRange (p q : ℕ) [Fact p.Prime]
    [Fact q.Prime] (hdvd : q ∣ p - 1) (α : (ZMod p)ˣ) :
    qthPowerResidueFast p q α = true ↔ α ∈ qthPowerRange p q :=
  sorry

/-- Work analysis of the `q`-th power residue test: binary exponentiation by `(p - 1) / q` uses at most
`2 * Nat.size ((p - 1) / q) + 1` group multiplications. -/
def qthPowerFastWork (p q : ℕ) : ℕ :=
  2 * Nat.size ((p - 1) / q) + 1

/-- Defining equation of the work count of the `q`-th power residue test. -/
theorem qthPowerFastWork_eq (p q : ℕ) :
    qthPowerFastWork p q = 2 * Nat.size ((p - 1) / q) + 1 :=
  rfl

end ZMod
