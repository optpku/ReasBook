/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.NumberTheory.ZMod.OddModulus
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.ZMod.Basic

/-!
# Assumption 2.8.1 (Shoup §2.8): `n` is odd

The source fixes a standing modelling convention for the whole section on quadratic residues:

> To avoid some annoying technicalities, from now on, we shall consider only the case where `n`
> is odd.

This is a caller-supplied hypothesis on the modulus `n` that every later §2.8 statement carries; it
is not itself an assertion to be proved. Its mathematical content is exactly `n` is odd, i.e.
`2 ∤ n`, equivalently `2` is coprime to `n`, equivalently `2` is a unit of `ZMod n`.

## Translation

The canonical owner of "`n` is odd" is mathlib's `Odd n`; the shared reusable predicate
`ZMod.IsOddModulus n` (in `ReasLib.NumberTheory.ZMod.OddModulus`) unfolds to `Odd n` and is the named
form of the §2.8 standing hypothesis, threadable through later items as an explicit `Prop`
hypothesis. The defining bridge `ZMod.isOddModulus_iff` relates it to `Odd n`.
-/

/- Assumption 2.8.1: the standing convention of §2.8 that the modulus `n` is odd, "we shall consider
only the case where `n` is odd", expressed by the shared predicate `ZMod.IsOddModulus` and its
bridge `ZMod.isOddModulus_iff` to the canonical mathlib owner `Odd n`.
-/
#check (ZMod.IsOddModulus : ℕ → Prop)
#check (ZMod.isOddModulus_iff : ∀ n : ℕ, ZMod.IsOddModulus n ↔ Odd n)
#check (Odd : ℕ → Prop)
