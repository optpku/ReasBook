/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.Eval.Defs

/-!
# Remark 16.4.1

"A computational introduction to number theory and algebra", §16.4 (*Polynomial evaluation*):

> Let `E` be an `R`-algebra. Consider the ring of polynomials `R[X]`. Any polynomial
> `g ∈ R[X]` naturally defines a function on `E`: if `g = Σᵢ aᵢ Xⁱ`, with each `aᵢ ∈ R`, and
> `α ∈ E`, then `g(α) := Σᵢ aᵢ αⁱ`.

The construction is the canonical mathlib evaluation map `Polynomial.eval₂`, applied to the
structure map `algebraMap R E` and an element `α : E`.
-/

open Polynomial

/- Remark 16.4.1: for a commutative semiring `R`, a commutative `R`-algebra `E`, a polynomial
`g ∈ R[X]`, and `α ∈ E`, the evaluation `g(α)` is
`Polynomial.eval₂ (algebraMap R E) α g : E`. -/
#check (fun (R E : Type) [CommSemiring R] [CommSemiring E] [Algebra R E] (g : R[X]) (α : E) ↦
    Polynomial.eval₂ (algebraMap R E) α g :
  ∀ (R E : Type) [CommSemiring R] [CommSemiring E] [Algebra R E], R[X] → E → E)

public section
namespace ANTLocal.Ch16

open scoped BigOperators

/-- The evaluation formula in the paragraph split across Job items (PDF p. 443). -/
theorem polynomialEvaluation_eq_sum
    {R E : Type*} [CommRing R] [CommRing E] [Algebra R E]
    (g : R[X]) (a : E) :
    aeval a g = ∑ i ∈ g.support, g.coeff i • a ^ i := by
  sorry

end ANTLocal.Ch16
end
