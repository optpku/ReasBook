/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch12.Proposition_12_2_1_JacobiHom

/-
# Notation 12.2.1

For an odd positive integer `n` the source defines the Jacobi map
`J_n : (ZMod n)ˣ → ℤˣ` by sending the residue class `[a]_n` of a unit to the Jacobi
symbol `jacobiSym a n`. The canonical owner of this map is `jacobiSym.jacobiUnits`,
with `ℤˣ` playing the role of the value set `{±1}`. The source's odd-positive
hypothesis is subsumed by the ambient `[NeZero n]` assumption of that map.
-/

open NumberTheorySymbols

namespace jacobiSym

/-
Notation 12.2.1: the Jacobi map `J_n : (ZMod n)ˣ →* ℤˣ`, sending a unit to the Jacobi
symbol `J(a | n)` of its canonical representative `[a]_n`, with codomain `ℤˣ` for `{±1}`.

Its well-definedness, range and multiplicativity are the statements of Proposition 12.2.1
(`jacobiSym.isWellDefined`, `jacobiSym.jacobiSym_eq_one_or_neg_one_of_coprime`,
`jacobiSym.jacobiUnits_map_mul`), and its kernel is the subgroup `(jacobiUnits n).ker`
via `jacobiSym.jacobiUnits_ker_iff`.
-/
#check @jacobiSym.jacobiUnits

-- The defining formula `J_n([a]_n) = J(a | n)`, evaluated through the coercion `ℤˣ → ℤ`.
#check @jacobiSym.jacobiUnits_apply

-- The defining formula for any integer numerator `a` whose residue class is `[a]_n`.
#check @jacobiSym.jacobiUnits_apply_intCast

-- The kernel of the Jacobi map as a subgroup of `(ZMod n)ˣ`, characterized by membership.
#check @jacobiSym.jacobiUnits_ker_iff
#check @MonoidHom.ker

end jacobiSym

/-- The source's map on the units of an odd positive modulus, evaluated at an integer representative. -/
public theorem jacobiMap_odd_apply {n : ℕ} [NeZero n] (hn : Odd n)
    (u : (ZMod n)ˣ) (a : ℤ) (ha : (a : ZMod n) = (u : ZMod n)) :
    ((jacobiSym.jacobiUnits n u : ℤˣ) : ℤ) = jacobiSym a n :=
  jacobiSym.jacobiUnits_apply_intCast u ha
