/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.Algebra.SetClosure

/-!
# Definition 3.1.4: a subset closed under a binary operation

If `op` is a binary operation on `S` and `S' ⊆ S`, then `S'` is closed under `op` if
`op a b ∈ S'` for all `a, b ∈ S'`. The reusable owner is `Set.IsClosedUnder` in
`ReasLib.Algebra.SetClosure`, with its unfolding lemma `Set.isClosedUnder_iff`; the hypothesis
`S' ⊆ S` is automatic from `S' : Set S`.
-/

universe u

section

variable (S : Type u)

/- Definition 3.1.4: closure of a subset under an explicit binary operation. -/
#check (Set.IsClosedUnder : (S → S → S) → Set S → Prop)

end
