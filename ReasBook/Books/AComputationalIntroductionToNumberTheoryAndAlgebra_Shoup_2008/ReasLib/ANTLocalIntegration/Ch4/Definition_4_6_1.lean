/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch4.Assumption_4_6_1
public import Mathlib.Data.Rat.Defs

/-!
# Definition 4.6.1 (source §4.6, printed p.90): the rational reconstruction problem

Source passage (Shoup, §4.6, "Rational reconstruction and applications"), the sentence naming the
task:

See Shoup, *A Computational Introduction to Number Theory and Algebra* (2008), PDF p. 108.


Here `n, b, r*, t* ∈ ℤ` are "as in the above theorem": condition (4.8) of Theorem 4.6.1 asks for a
pair `(r', t')` with `r' ≡ b * t' (mod n)`, `|r'| ≤ r*`, and `0 < |t'| ≤ t*`. The source is naming a
computational existence task, not introducing new data: the observable pair is already owned by
`RationalReconstruction.ThueCongruenceWitness` of Assumption 4.6.1, and the uniqueness consequence
`r / t = r' / t'` is owned by `RationalReconstruction.divInt_eq_of_modEq` of Theorem 4.6.1. The
predicate `IsRationalReconstructionProblem` records only the task's solvability, so that later
stages can assume or conclude it without re-spelling the existential. The "as in the above theorem"
standing hypotheses `r* ≥ 0`, `t* > 0`, `n > 2 * r* * t*` are not part of the task; they are
hypotheses of the uniqueness bridge. Only statements are provided: every proof body is `:= sorry`.
-/

public section

namespace RationalReconstruction

/-- `Definition 4.6.1` (source §4.6, printed p.90): the rational reconstruction problem. For
`n, b, r*, t* ∈ ℤ` "as in the above theorem", the problem asks for integers `r', t' ∈ ℤ` satisfying
condition (4.8): the congruence `r' ≡ b * t' (mod n)`, the numerator bound `|r'| ≤ r*`, and the
denominator bounds `0 < |t'| ≤ t*`. The predicate holds exactly when such a pair exists; the source
calls this solvability question "the rational reconstruction problem". The concrete witness data is
not stored here (it lives in `ThueCongruenceWitness`); this is a `Prop` recording whether the task
can be solved for the given parameters. In Lean `|x|` is written `x.natAbs` and the congruence is
the mathlib notation `· ≡ · [ZMOD ·]`. -/
def IsRationalReconstructionProblem (n b rStar tStar : ℤ) : Prop :=
  ∃ r' t' : ℤ,
    Int.ModEq n (b * t') r' ∧ r'.natAbs ≤ rStar ∧ 0 < t'.natAbs ∧
      t'.natAbs ≤ tStar.natAbs

/-- Normal form of `IsRationalReconstructionProblem`: solvability of the reconstruction task is
exactly the bare existential over the (4.8) pair, spelled out with the congruence `Int.ModEq` and
the `natAbs` rectangle. This companion unfolds the predicate for downstream rewriting and
hypothesis use. -/
theorem IsRationalReconstructionProblem_iff (n b rStar tStar : ℤ) :
    IsRationalReconstructionProblem n b rStar tStar ↔
      ∃ r' t' : ℤ,
        Int.ModEq n (b * t') r' ∧ r'.natAbs ≤ rStar ∧ 0 < t'.natAbs ∧
          t'.natAbs ≤ tStar.natAbs :=
  sorry

/-- Direction from the concrete data owner to the named task: a bundled witness
`w : ThueCongruenceWitness n b rStar tStar` is a pair satisfying (4.7), hence a solution of the
rational reconstruction problem `IsRationalReconstructionProblem n b rStar tStar`. This bridges
Assumption 4.6.1's data owner to Definition 4.6.1's naming. -/
theorem problem_of_witness (n b rStar tStar : ℤ)
    (w : ThueCongruenceWitness n b rStar tStar) :
    IsRationalReconstructionProblem n b rStar tStar :=
  sorry

/-- Direction from the named task to the concrete data owner: solvability of the rational
reconstruction problem yields a solution pair, packaged as `Nonempty (ThueCongruenceWitness ...)`.
This recovers Assumption 4.6.1's witness bundle from Definition 4.6.1's solvability predicate. -/
theorem exists_witness_of_problem (n b rStar tStar : ℤ)
    (h : IsRationalReconstructionProblem n b rStar tStar) :
    Nonempty (ThueCongruenceWitness n b rStar tStar) :=
  sorry

/-- The uniqueness consequence the source attaches to the task: under the "as in the above
theorem" hypotheses `r* ≥ 0`, `t* > 0`, `n > 2 * r* * t*`, a hidden (4.7) pair `w` and any
solution `(r', t')` of the reconstruction problem define the same fraction,
`(w.r : ℚ) / w.t = (r' : ℚ) / t'`. The source's "if we do this, then by the theorem, we know that
`r / t = r' / t'`" asserts equality of the two ratios, not uniqueness of the pair; scaled pairs
remain solutions. This is channelled through Theorem 4.6.1's uniqueness
`RationalReconstruction.divInt_eq_of_modEq`. -/
theorem ratio_unique_of_problem (n b rStar tStar : ℤ)
    (hrStar : 0 ≤ rStar) (htStar : 0 < tStar) (hbig : 2 * rStar * tStar < n.natAbs)
    (w : ThueCongruenceWitness n b rStar tStar) {r' t' : ℤ}
    (h : Int.ModEq n (b * t') r' ∧ 0 ≤ rStar ∧ r'.natAbs ≤ rStar ∧ 0 < t'.natAbs ∧
      t'.natAbs ≤ tStar.natAbs)
    (ht : w.t ≠ 0) (ht' : t' ≠ 0) :
    (w.r : ℚ) / w.t = (r' : ℚ) / t' :=
  sorry

end RationalReconstruction

end
