/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch12.Proposition_12_2_1_JacobiHom
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch12.Theorem_12_2_1
public import Mathlib.Data.ZMod.Units

/-!
# Proposition 12.2.1 (Shoup, §12.2 "The Jacobi symbol")

For a modulus `n`, the map `J_n : Z_n^* → {±1}` is defined by `J_n(a mod n) = J(a | n)`.
The source records four facts: the definition is unambiguous by Theorem 12.2.1 (iii);
its image lies in `{±1}` because `gcd(a, n) = 1` gives `J(a | n) = ±1`; it is a group
homomorphism by Theorem 12.2.1 (i); and therefore its kernel is a subgroup of `Z_n^*`.

In Lean, `Z_n^*` is `(ZMod n)ˣ`, `{±1}` is the units `ℤˣ`, and the map is
`jacobiSym.jacobiUnits n : (ZMod n)ˣ →* ℤˣ`, defined for every `[NeZero n]`. The value-range
clause is mathlib's `jacobiSym.eq_one_or_neg_one` together with `jacobiSym.gcd_val_unit`, and the
homomorphism clause is the `MonoidHom` structure of `jacobiSym.jacobiUnits`. The kernel clause is
the canonical `MonoidHom.ker : Subgroup (ZMod n)ˣ` below.
-/

open NumberTheorySymbols

public section

namespace jacobiSym

/-- Proposition 12.2.1 (1): the definition `J_n(a mod n) = J(a | n)` is unambiguous: if two
integer numerators represent the same class in `ZMod n`, then their Jacobi symbols agree. For the book odd-modulus setting, residue invariance is inherited from the
Jacobi symbol mod-left theorem. -/
theorem isWellDefined {n : ℕ} [NeZero n] {a b : ℤ} (h : (a : ZMod n) = (b : ZMod n)) :
    jacobiSym a n = jacobiSym b n := sorry

/-- Proposition 12.2.1 (4): `Ker J_n = ker (jacobiUnits n)` is a subgroup of `(ZMod n)ˣ`,
namely the kernel of the monoid homomorphism `jacobiUnits n : (ZMod n)ˣ →* ℤˣ`. -/
noncomputable def jacobiKernel (n : ℕ) [NeZero n] : Subgroup (ZMod n)ˣ :=
  (jacobiUnits n).ker

/-- Proposition 12.2.1 (4): `u ∈ Ker J_n` precisely when `jacobiUnits n u = 1`. -/
theorem mem_jacobiKernel_iff {n : ℕ} [NeZero n] (u : (ZMod n)ˣ) :
    u ∈ jacobiKernel n ↔ jacobiUnits n u = 1 := sorry

end jacobiSym

end
