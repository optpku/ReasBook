/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch5.Definition_5_8_1_ArithmeticProgression
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch5.Definition_5_8_1_ResidueClass

/-!
# Definition 5.8.1: arithmetic progressions

Shoup, *A Computational Introduction to Number Theory and Algebra*, §5.5.4 ("Primes in arithmetic
progressions"): let `d` be a positive integer and `a` any integer. An arithmetic progression with
first term `a` and common difference `d` consists of all integers of the form `a + d * m`,
`m = 0, 1, 2, …`.

The reusable owner of this notion is the set `Int.arithmeticProgression a d`, with the membership
and residue-class API around it:
`Ch5.Definition_5_8_1_ArithmeticProgression` owns the set `Int.arithmeticProgression`,
its defining unfolding `Int.arithmeticProgression_def`, and the membership characterization
`Int.mem_arithmeticProgression`; `Ch5.Definition_5_8_1_ResidueClass` owns the congruence bridge
`Int.mem_arithmeticProgression_iff_modEq` recovering the source's reading of the progression as the
residue class `{n : n ≡ a (mod d)}`, together with the first-term lemma
`Int.mem_arithmeticProgression_zero` and the divisibility construction
`Int.mem_arithmeticProgression_of_dvd_sub`.

Because the canonical statements were already stated (and will be proved) in those modules, this
source-facing file does not restate them; it records the labelled entry points on the primary owner
`Int.arithmeticProgression`, so downstream §5.5.4 work (Dirichlet's theorem, `π(x; d, a)`) can
`#check` the exact names it will use.
-/

namespace Int

/- Definition 5.8.1: the arithmetic progression with first term `a` and common difference `d`
consists of all integers of the form `a + d * m`, `m = 0, 1, 2, …`; the reusable owner of this
notion is the set `Int.arithmeticProgression a d`, with membership and residue-class API in the
sibling foundation modules. -/
#check @arithmeticProgression
#check @arithmeticProgression_def
#check @mem_arithmeticProgression

-- Residue-class and construction views (source prose: the progression is the
-- residue class `{n : n ≡ a (mod d)}` for `d > 0`, and its terms satisfy `x ≡ a (mod d)`).
#check @mem_arithmeticProgression_iff_modEq
#check @mem_arithmeticProgression_zero
#check @mem_arithmeticProgression_of_dvd_sub

end Int
