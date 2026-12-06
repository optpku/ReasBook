/-
Authors: Yankun Wang
-/

module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.ZMod.Units
public import Mathlib.Algebra.GroupWithZero.Units.Fintype

/-!
# Decidable units test and termination event of the resampling loop

The termination event of a draw stream is `∃ k, isUnit (draw k ω) = true`, with `isUnit` the
units test `gcd(y, n) = 1` of §9.3. This module owns the decidable units test and records that the
termination event is decidable as a named reusable instance, so that the total pointwise output
selector of the resampling algorithm can branch on it without local instance switching.
-/

@[expose] public section

universe u

namespace ProbabilisticAlgorithm

/-- The units test `gcd(y, n) = 1` of the resampling algorithm, read on the integral
representative `y.val` of a residue class modulo `n`. -/
def isUnit {n : ℕ} (y : ZMod n) : Bool :=
  Nat.Coprime y.val n

/-- The termination event of the resampling loop: some attempt passes the units test. -/
def Terminates {n : ℕ} {Ω : Type u} (draw : ℕ → Ω → ZMod n) (ω : Ω) : Prop :=
  ∃ k : ℕ, isUnit (draw k ω) = true

/-- The total form of the termination event: at every execution, some attempt passes the units
test. This is the real termination obligation of the redraw loop, isolated from the data. -/
def TerminatesEverywhere {n : ℕ} {Ω : Type u} (draw : ℕ → Ω → ZMod n) : Prop :=
  ∀ ω : Ω, Terminates draw ω

/-- The termination event is decidable, since some attempt passes the units test. -/
noncomputable instance instDecidableTerminates {n : ℕ} {Ω : Type u} (draw : ℕ → Ω → ZMod n)
    (ω : Ω) : Decidable (Terminates draw ω) :=
  Classical.propDecidable _

/-- The termination evidence at `ω` under the total termination obligation. -/
theorem TerminatesEverywhere.some {n : ℕ} {Ω : Type u} {draw : ℕ → Ω → ZMod n}
    (h : TerminatesEverywhere draw) (ω : Ω) : Terminates draw ω :=
  h ω

/-- The source hypothesis `2 ≤ n` yields the ambient finiteness side condition `NeZero n` that
`ZMod n` needs for its `Fintype` and uniform-law API. -/
theorem neZero_of_two_le {n : ℕ} (hn : 2 ≤ n) : NeZero n :=
  ⟨by omega⟩

end ProbabilisticAlgorithm

end
