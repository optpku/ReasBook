/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch3.Notation_3_4_2_QuoRem

/-!
# Notation 3.4.2: floor quotient and corresponding remainder

For a nonzero divisor the pair uses `Int.fdiv` and `Int.fmod`. Positive and negative
divisors have their respective remainder ranges.
-/

public section

namespace Ch3

/-- Notation 3.4.2: `Ch3.QuoRem x y` is the source's quotient/remainder pair
`(⌊x/y⌋, x mod y)`. This is a canonical-reuse record of the foundation owner
`Ch3.Notation_3_4_2_QuoRem`; the defining declaration and its companion API live there. -/
def QuoRemEntry : ℤ → ℤ → ℤ × ℤ :=
  QuoRem

-- Canonical Lean anchors for the item: the carrier `ℤ`, the floor quotient `x / y`
-- (`Int.ediv`/`Int.fdiv`), the remainder `x % y` (`Int.emod`), and the reusable pair owner.
#check Int.fdiv
#check Int.fmod
#check Ch3.QuoRem
#check Ch3.QuoRem_def
#check Ch3.QuoRem_fst
#check Ch3.QuoRem_snd
#check Ch3.QuoRem_spec
#check Ch3.QuoRem_spec_neg

end Ch3

end
