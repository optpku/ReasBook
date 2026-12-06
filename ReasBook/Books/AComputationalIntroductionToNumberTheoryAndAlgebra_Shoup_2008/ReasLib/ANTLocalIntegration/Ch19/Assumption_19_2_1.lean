/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch19.Assumption_19_2_1_Params

/-!
# Assumption 19.2.1: standing setup for §19.2

"For the remainder of this section, `F` denotes a finite field of cardinality `q = p ^ w`, where
`p` is prime and `w ≥ 1`."

The parameters are intrinsic to `F`: `p = ringChar F` is the characteristic of `F`, `w` is the
exponent supplied by `FiniteField.card`, and `q = Fintype.card F`. The reusable carrier
`Ch19.FiniteFieldParams F` and the canonical construction `Ch19.finiteFieldParams F` live in
`Ch19/Assumption_19_2_1_Params.lean`; this file holds the source-facing labeled entries, one
atomic theorem per clause of the assumption.
-/

public section

universe u

namespace Ch19

/-- `Assumption 19.2.1 (1)`. The parameter `p` of a finite field `F` is prime. -/
theorem assumption_19_2_1_1 (F : Type u) [Field F] [Fintype F] :
    (finiteFieldParams F).p.Prime := sorry

/-- `Assumption 19.2.1 (2)`. The exponent `w` of a finite field `F` satisfies `w ≥ 1`. -/
theorem assumption_19_2_1_2 (F : Type u) [Field F] [Fintype F] :
    1 ≤ (finiteFieldParams F).w := sorry

/-- `Assumption 19.2.1 (3)`. The cardinality `q` of a finite field `F` satisfies `q = p ^ w`. -/
theorem assumption_19_2_1_3 (F : Type u) [Field F] [Fintype F] :
    (finiteFieldParams F).q = (finiteFieldParams F).p ^ (finiteFieldParams F).w := sorry

/-- `Assumption 19.2.1 (4)`. The parameter `q` is the cardinality `Fintype.card F` of `F`. -/
theorem assumption_19_2_1_4 (F : Type u) [Field F] [Fintype F] :
    (finiteFieldParams F).q = Fintype.card F := sorry

/-- `Assumption 19.2.1 (5)`. The parameter `p` is the characteristic of `F`, in the form
`CharP F (finiteFieldParams F).p`. -/
theorem assumption_19_2_1_5 (F : Type u) [Field F] [Fintype F] :
    CharP F (finiteFieldParams F).p := sorry

end Ch19

-- Canonical mathlib owners of the assumed setup.
#check @FiniteField.card
#check @FiniteField.isPrimePow_card
#check @FiniteField.pow_finrank_eq_card
