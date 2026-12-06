/-
Authors: Yankun Wang
-/

module

public import Mathlib.GroupTheory.Finiteness
public import Mathlib.RingTheory.Int.Basic

@[expose] public section

/-!
# Exercise 6.5.2: the units of `ℚ` are not finitely generated

Shoup, Exercise 6.5.2 asks to show that the multiplicative group `ℚˣ` is not finitely generated.
The source states this as `ℚ^*` (the nonzero rationals under multiplication), which is mathlib's
unit group `ℚˣ` of the field `ℚ`.

The proof idea, recorded as an auxiliary statement, is that no positive rational prime `p` is a
root of unity in `ℚˣ`, so the elements `(p : ℚ)` generate infinitely many distinct cyclic
subgroups and a finite generating set cannot produce all of `ℚˣ`.
-/

/-- Exercise 6.5.2: the multiplicative group of nonzero rationals, `ℚˣ`, is not finitely
generated. -/
theorem not_fg_ratUnits : ¬ Group.FG ℚˣ :=
  sorry

/-- Supporting fact for Exercise 6.5.2: for a positive rational prime `p`, the unit `(p : ℚ)` has
infinite order, i.e. the powers `p ^ n` with `n : ℕ` are all distinct in `ℚˣ`. -/
theorem prime_ratUnit_injective_pow (p : ℕ) (hp : p.Prime) :
    Function.Injective fun n : ℕ ↦
      (Units.mk0 (p : ℚ) (Nat.cast_ne_zero.mpr hp.ne_zero)) ^ n :=
  sorry
