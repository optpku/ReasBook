/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch17.Exercise_17_1_3_Horner

/-!
# Exercise 17.1.3 (source Exercise 17.2, §17.1): Horner's rule

Source (Shoup, §17.1 "Basic arithmetic", Exercise 17.2):

> "Given a polynomial `g ∈ R[X]` and an element `x ∈ R`, ... Horner's rule computes `g(x)`
> as follows: `y ← 0_R`; for `i ← k - 1` down to `0` do `y ← yx + aᵢ`; output `y`. Show
> that this algorithm correctly computes `g(x)` using `k` multiplications in `R` and `k`
> additions in `R`."

Here `g = ∑_{i=0}^{k-1} aᵢ Xⁱ` is represented by the coefficient list `a` of length
`k = a.length`, and the loop by the explicit computation
`evalHornerList x a = a.foldr (fun aᵢ y ↦ y * x + aᵢ) 0` from
`Ch17.Exercise_17_1_3_Horner`. The three independent clauses of the source are stated
atomically below: correctness, `k` multiplications, and `k` additions. The `k = 0` case
is covered as well, where the loop performs no operations and outputs `0_R = 0(x)`.
-/

public section

namespace PolyQuotient

universe u

variable {R : Type u} [CommSemiring R]

/-- Exercise 17.1.3 (1): Horner's rule correctly computes `g(x)`. For every coefficient list `a` and
every `x ∈ R`, the fold `evalHornerList x a` equals the evaluation at `x` of the corresponding
polynomial `g = ∑_{i < a.length} aᵢ Xⁱ`; in particular the empty list gives `0_R = 0(x)`. -/
theorem exercise_17_1_3_correctness (a : List R) (x : R) :
    evalHornerList x a = (hornerPoly a).eval x :=
  sorry

/-- Exercise 17.1.3 (2): Horner's rule uses `k = a.length` multiplications in `R`, where
`hornerMultiplications x a` counts the multiplication operands `y * x` in the explicit step
schedule `hornerSteps x a` of the loop. -/
theorem exercise_17_1_3_mul_count (a : List R) (x : R) :
    hornerMultiplications x a = a.length :=
  sorry

/-- Exercise 17.1.3 (3): Horner's rule uses `k = a.length` additions in `R`, where
`hornerAdditions x a` counts the added coefficients in the explicit step schedule
`hornerSteps x a` of the loop. -/
theorem exercise_17_1_3_add_count (a : List R) (x : R) :
    hornerAdditions x a = a.length :=
  sorry

end PolyQuotient

-- Canonical anchors: the explicit Horner data and the polynomial evaluation owner.
#check PolyQuotient.evalHornerList
#check PolyQuotient.hornerPoly
#check PolyQuotient.evalHornerList_cons
#check PolyQuotient.evalHornerList_eq_foldl
#check PolyQuotient.evalHornerList_hornerPoly
#check PolyQuotient.hornerPoly_eval
#check PolyQuotient.hornerSteps
#check PolyQuotient.evalHornerList_nil
#check PolyQuotient.hornerSteps_length
#check PolyQuotient.hornerSteps_get_fst
#check PolyQuotient.hornerMultiplications
#check PolyQuotient.hornerAdditions
#check Polynomial.eval

end
