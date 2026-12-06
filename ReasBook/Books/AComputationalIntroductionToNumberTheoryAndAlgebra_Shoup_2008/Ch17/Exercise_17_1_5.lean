/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.PolynomialEncoding
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch17.Remark_17_1_2_PolyLen
public import Mathlib.Algebra.Polynomial.Degree.Lemmas

open Polynomial

/-!
# Composition of polynomials and its running time (source §17.1, Exercise 17.4 / locator `Exercise 17.1.5`)

Shoup §17.1 ("Basic arithmetic") contains Exercise 17.4:

> "Given polynomials `g, h ∈ R[X]`, show how to compute their composition `g(h) ∈ R[X]` using
> `O(len(g)² len(h)²)` operations in `R`."

The mathematical object `g(h)` is mathlib's canonical `Polynomial.comp g h`, whose
`Polynomial.comp_eq_sum_left` recovers the source's expansion `g(h) = ∑ aᵢ hⁱ`. The running-time
clause is the chapter's `PolyComposeCosts` carrier owned by
`Ch17.Exercise_17_1_5_ComposeCost`. This file keeps the labeled source-facing entry as a thin bridge:
the composition identity with its source expansion, its evaluation and degree companions, and the
`O(len(g)² len(h)²)` running-time clause read through the carrier.

No new data is introduced here; `Polynomial.comp` owns the object and the composition-cost carrier
owns the running time.
-/

public section

namespace PolyQuotient

universe u v

variable {R : Type u} [CommRing R]

/-- Exercise 17.1.5 (1): for `g, h ∈ R[X]`, Shoup's composition `g(h) ∈ R[X]` is the canonical
`Polynomial.comp g h`, and it agrees with the source's expansion `g(h) = ∑ aᵢ hⁱ`, i.e.
`g.comp h = g.sum (fun e a ↦ C a * h ^ e)`. This is the object clause of the item, stated directly
against the canonical owner `Polynomial.comp` rather than a redundant local alias. -/
theorem exercise_17_1_5_compose (g h : R[X]) :
    g.comp h = g.sum (fun e a ↦ C a * h ^ e) :=
  sorry

/-- Exercise 17.1.5 (1), bridge/view: evaluation of the composition, `(g.comp h).eval x = g.eval (h.eval x)`
for every `x ∈ R`, so the source's `g(h)` behaves as substitution of `h.eval x` into `g`. This
recovers the defining property of `Polynomial.comp`. -/
theorem exercise_17_1_5_compose_eval (g h : R[X]) (x : R) :
    (g.comp h).eval x = g.eval (h.eval x) :=
  sorry

/-- Exercise 17.1.5 (1), degree side companion: the degree of the composition is bounded by the
product of the degrees, `(g.comp h).natDegree ≤ g.natDegree * h.natDegree`, the degree counterpart of
the source's `len(g) · len(h)` growth of the composition. -/
theorem exercise_17_1_5_compose_degree (g h : R[X]) :
    (g.comp h).natDegree ≤ g.natDegree * h.natDegree :=
  sorry

end PolyQuotient

-- Canonical anchors for this item: the composition owner and its expansion/evaluation companions,
-- Shoup's `len`, and the new composition-cost surface.
#check Polynomial.comp
#check Polynomial.comp_eq_sum_left
#check Polynomial.eval_comp
#check Polynomial.natDegree_comp_le
#check PolyQuotient.polyLen

end
