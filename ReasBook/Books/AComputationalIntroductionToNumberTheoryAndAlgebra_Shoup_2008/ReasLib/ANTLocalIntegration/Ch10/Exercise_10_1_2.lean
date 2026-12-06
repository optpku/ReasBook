/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch10.Definition_10_1_3_Carmichael

/-!
# Carmichael numbers satisfy Fermat's little theorem (source §10.2, Exercise 10.2)

Source (Shoup, §10.2, Exercise 10.2): if `n` is a Carmichael number, then `α ^ n = α` for every
`α ∈ Zₙ`. The conclusion quantifies over the whole residue ring `ZMod n`, including the
non-units, so it is a genuine consequence of the defining Fermat-set condition
`Ch10.IsCarmichael` rather than a unit-only power law.
-/

public section

namespace Ch10

/-- Exercise 10.1.2. Carmichael numbers satisfy Fermat's little theorem: if `n` is a Carmichael
number, then `α ^ n = α` for every residue `α : ZMod n`. -/
theorem pow_eq_self_of_isCarmichael {n : ℕ} (h : IsCarmichael n) (α : ZMod n) :
    α ^ n = α := sorry

end Ch10
