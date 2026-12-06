/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch2.Proposition_2_8_1

/-!
# Square roots of quadratic residues modulo `n`

For integers `a` and `n`, if `a` is a quadratic residue modulo `n` — i.e. its residue class in
`ZMod n` is a square — then the congruence `b ^ 2 ≡ a (mod n)` is solvable in integers `b`.

The residue and square-root predicates are the shared owners `ZMod.QuadraticResidue` and
`ZMod.IsSquareRoot`; the predicate-level equivalence is
`ZMod.QuadraticResidue.iff_exists_isSquareRoot`.
-/

public section

namespace ZMod

/-- If an integer `a` is a quadratic residue modulo `n`, then there is an integer `b` whose
square is congruent to `a` modulo `n`. No coprimality or parity hypothesis on `n` is needed. -/
theorem exists_isSquareRoot_of_quadraticResidue {n : ℕ} {a : ℤ} (h : QuadraticResidue n a) :
    ∃ b : ℤ, IsSquareRoot n b a :=
  sorry

end ZMod

end
