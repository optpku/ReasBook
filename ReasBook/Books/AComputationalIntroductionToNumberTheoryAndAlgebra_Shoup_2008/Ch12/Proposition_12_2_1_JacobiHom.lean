/-
Authors: Yankun Wang
-/

module

public import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
public import Mathlib.Data.ZMod.Units

/-!
# The Jacobi character on `ZMod n)ˣ`

The map `J_n : (ZMod n)ˣ → {±1}` sends a unit to the Jacobi symbol of its canonical residue
representative. Its codomain `ℤˣ` is mathlib's owner for `{±1}`. This file contains the concrete
map, its evaluation and congruence bridges, and the kernel membership API.
-/

open NumberTheorySymbols

@[expose] public section

namespace jacobiSym

/-- The canonical nonnegative representative of a unit of `ZMod n` is coprime to `n`, so its
Jacobi symbol has gcd one with `n`. -/
theorem gcd_val_unit (n : ℕ) [NeZero n] (u : (ZMod n)ˣ) :
    ((u : ZMod n).val : ℤ).gcd (n : ℤ) = 1 := sorry

/-- The sign of `J(a | n)` as an element of `ℤˣ`, evaluated at the canonical representative of a
unit `u : (ZMod n)ˣ`. -/
noncomputable def jacobiSign (n : ℕ) [NeZero n] (u : (ZMod n)ˣ) : ℤˣ :=
  if h : jacobiSym ((u : ZMod n).val : ℤ) n = 1 then 1 else
    Units.mkOfMulEqOne (-1) (-1) (by
      rcases eq_one_or_neg_one (gcd_val_unit n u) with h1 | h1
      · exact absurd h1 h
      · simp)

/-- The sign of the Jacobi symbol of a unit, as an integer, is the Jacobi symbol itself. -/
theorem jacobiSign_apply (n : ℕ) [NeZero n] (u : (ZMod n)ˣ) :
    ((jacobiSign n u : ℤˣ) : ℤ) = jacobiSym ((u : ZMod n).val : ℤ) n := sorry

/-- The Jacobi character `J_n : (ZMod n)ˣ →* ℤˣ`, sending a unit to the Jacobi symbol of its
canonical representative; `ℤˣ` is the codomain owner for `{±1}`.

Ordinary remark: its multiplicative laws are theorem fields of the `MonoidHom`; they are
proof obligations, so they remain deferred while the map data are concrete. -/
noncomputable def jacobiUnits (n : ℕ) [NeZero n] : (ZMod n)ˣ →* ℤˣ where
  toFun := jacobiSign n
  map_one' := sorry
  map_mul' := sorry

/-- Evaluation of the Jacobi character on the canonical representative of a unit. -/
theorem jacobiUnits_apply (n : ℕ) [NeZero n] (u : (ZMod n)ˣ) :
    ((jacobiUnits n u : ℤˣ) : ℤ) = jacobiSym ((u : ZMod n).val : ℤ) n := sorry

/-- The Jacobi character evaluated at a unit whose residue is given by an integer numerator. -/
theorem jacobiUnits_apply_intCast {n : ℕ} [NeZero n] (u : (ZMod n)ˣ) {a : ℤ}
    (ha : (a : ZMod n) = (u : ZMod n)) :
    ((jacobiUnits n u : ℤˣ) : ℤ) = jacobiSym a n := sorry

/-- Membership in the kernel of the Jacobi character, in integer form. -/
theorem jacobiUnits_ker_iff {n : ℕ} [NeZero n] (u : (ZMod n)ˣ) :
    u ∈ (jacobiUnits n).ker ↔ jacobiSym ((u : ZMod n).val : ℤ) n = 1 := sorry

end jacobiSym
