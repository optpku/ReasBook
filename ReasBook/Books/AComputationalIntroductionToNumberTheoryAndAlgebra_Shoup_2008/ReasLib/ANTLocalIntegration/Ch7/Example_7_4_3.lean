/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Polynomial.AlgebraMap

/-!
# Example 7.4.3: evaluation in `R[X]` is polynomial composition

Shoup, §7.2.3 "Polynomial evaluation" (printed Example 7.31): if `E = R[X]`, then evaluating
`g ∈ R[X]` at a point `α ∈ E` amounts to polynomial composition. For `g = X² + X` and
`α = X + 1`, one gets `g(α) = X² + 3X + 2`.

The source works over a ring `R`; the formalization uses the weakest canonical commutative
setting in which `Polynomial.comp` and `Polynomial.aeval` coincide, namely `CommRing R`.
Evaluation in `R[X]` is mathlib's `Polynomial.aeval`, and composition is `Polynomial.comp`.

All theorem bodies are `:= sorry`: this is the statement stage.
-/

public section

universe u

namespace Ch7

/-- Example 7.4.3. The polynomial `g = X² + X ∈ R[X]` in the source's worked instance. -/
noncomputable def example_7_4_3_g (R : Type u) [CommRing R] : Polynomial R :=
  Polynomial.X ^ 2 + Polynomial.X

/-- The evaluation point `α = X + 1 ∈ R[X]` in the source's worked instance. -/
noncomputable def example_7_4_3_alpha (R : Type u) [CommRing R] : Polynomial R :=
  Polynomial.X + Polynomial.C 1

/-- Example 7.4.3. For `E = R[X]`, evaluating `g ∈ R[X]` at `α ∈ E` is polynomial composition:
`g(α) = g.comp α`, where evaluation is `Polynomial.aeval`. -/
theorem example_7_4_3_eval_eq_comp {R : Type u} [CommRing R] (g α : Polynomial R) :
    Polynomial.aeval α g = g.comp α :=
  sorry

/-- Example 7.4.3. With `g = X² + X` and `α = X + 1` in `R[X]`, the evaluated polynomial is
`g(α) = X² + 3X + 2`. -/
theorem example_7_4_3_worked (R : Type u) [CommRing R] :
    Polynomial.aeval (example_7_4_3_alpha R) (example_7_4_3_g R) =
      Polynomial.X ^ 2 + Polynomial.C 3 * Polynomial.X + Polynomial.C 2 :=
  sorry

end Ch7

end
