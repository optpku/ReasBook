/-
Authors: Yankun Wang
-/

module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Nat.PrimeFin
public import Mathlib.Algebra.Group.Even
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch2.Proposition_2_8_1

/-!
# Square-preservation for quadratic residues modulo composite moduli (Shoup, Exercise 2.39)

Reusable general-`a` square-preservation theory attached to the residue-ring reduction
`ZMod.castHom hd (ZMod m)` and the Chinese remainder isomorphism `ZMod.chineseRemainder hc`, owned
here in the item-owned foundation module because later Chapter-2 items on square classes modulo
composite moduli need it.

The source's "`a` is a quadratic residue modulo `n`" is the project-wide predicate
`ZMod.QuadraticResidue n a` (`Ch2/Proposition_2_8_1.lean`), definitionally `IsSquare (a : ZMod n)`;
the bridges `ZMod.QuadraticResidue.iff_isSquare`, `.iff_exists_sq`, `.coprime` and `.modEq_iff`
supply the square, witness, coprimality (`gcd(a, n) = 1` under the coprime circumstance) and
residue-class readings, so no second predicate is introduced here.

The lemmas below mirror mathlib's `-1`-specialized owners `ZMod.isSquare_neg_one_of_dvd` and
`ZMod.isSquare_neg_one_mul` (`Mathlib/NumberTheory/SumTwoSquares.lean`), which do not specialize to a
general integer `a` because `((-1 : ℤ) : ZMod n) ≠ (-1 : ZMod n)` for `n ≥ 2`.

Statements only; every proof body is `:= sorry`.
-/

public section

namespace ZMod

/-- If `a` is a square modulo `n` and `m` divides `n`, then `a` is a square modulo `m`. The
reduction is the canonical ring homomorphism `ZMod.castHom hd (ZMod m)`, under which square-ness is
preserved by `IsSquare.map`. This is the general-`a` analogue of `ZMod.isSquare_neg_one_of_dvd` and
provides the necessity direction of the source's prime-factor criterion. -/
theorem isSquare_intCast_of_dvd {m n : ℕ} (hd : m ∣ n) {a : ℤ}
    (h : IsSquare (a : ZMod n)) : IsSquare (a : ZMod m) :=
  sorry

/-- If `a` is a square modulo coprime moduli `m` and `n`, then `a` is a square modulo their product
`m * n`. The witnesses are combined through the Chinese remainder isomorphism
`ZMod.chineseRemainder hc`. This is the general-`a` analogue of `ZMod.isSquare_neg_one_mul` and is
the combination (sufficiency) step of the source's prime-factor criterion. -/
theorem isSquare_intCast_mul {m n : ℕ} (hc : m.Coprime n) {a : ℤ}
    (hm : IsSquare (a : ZMod m)) (hn : IsSquare (a : ZMod n)) :
    IsSquare (a : ZMod (m * n)) :=
  sorry

/-- The Chinese-remainder characterization of square-ness at a product of coprime moduli: for
coprime `m` and `n`, `a` is a square modulo `m * n` if and only if it is a square modulo `m` and
modulo `n`. -/
theorem isSquare_intCast_iff {m n : ℕ} (hc : m.Coprime n) {a : ℤ} :
    IsSquare (a : ZMod (m * n)) ↔ IsSquare (a : ZMod m) ∧ IsSquare (a : ZMod n) :=
  sorry

/-- Source-literal witness reading of the combination step: for coprime `m` and `n`, given square
roots of `a` modulo `m` and modulo `n`, there is an integer `b` with
`(b : ZMod (m * n)) ^ 2 = (a : ZMod (m * n))`. The witness `b` is the value at `a` of the Chinese
remainder isomorphism applied to the pair of roots. -/
theorem exists_intCast_sq_eq_of_isSquare_intCast {m n : ℕ} (hc : m.Coprime n) {a : ℤ}
    (hm : IsSquare (a : ZMod m)) (hn : IsSquare (a : ZMod n)) :
    ∃ b : ℤ, (b : ZMod (m * n)) ^ 2 = (a : ZMod (m * n)) :=
  sorry

end ZMod

end
