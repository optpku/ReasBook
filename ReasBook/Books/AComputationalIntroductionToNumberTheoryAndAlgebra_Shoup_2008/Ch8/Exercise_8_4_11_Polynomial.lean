/-
Authors: Yankun Wang
-/

module

public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Topology.ContinuousMap.Polynomial

/-!
# Bernstein approximation polynomials on the unit interval

This file defines the concrete polynomial
`B_{n,f} = ∑ k : Fin (n + 1), C (f (k/n)) * bernsteinPolynomial ℝ n k`
for an unrestricted function `f` on the unit interval. Continuity is not needed to form the
polynomial; it is only needed to compare it with Mathlib's continuous-map Bernstein approximation.
-/

open Polynomial unitInterval

@[expose] public section

noncomputable section

namespace Bernstein

/-- The `n`-th Bernstein approximation polynomial of a function `f` on the unit interval,
`∑ k : Fin (n + 1), binom(n,k) f(k/n) T^k (1-T)^(n-k)`. -/
def bernsteinPolynomialOnUnitInterval (f : I → ℝ) (n : ℕ) : Polynomial ℝ :=
  ∑ k : Fin (n + 1), C (f (bernstein.z k)) * bernsteinPolynomial ℝ n k

/-- The defining coefficient formula for the Bernstein approximation polynomial. -/
theorem bernsteinPolynomialOnUnitInterval_def (f : I → ℝ) (n : ℕ) :
    bernsteinPolynomialOnUnitInterval f n =
      ∑ k : Fin (n + 1),
        C (f (bernstein.z k)) *
          ((n.choose k : Polynomial ℝ) * X ^ (k : ℕ) * (1 - X) ^ (n - (k : ℕ))) :=
  rfl

/-- Evaluation of the Bernstein approximation polynomial at a point `x` of the unit interval is
the finite weighted sum `∑ k : Fin (n + 1), bernstein n k x * f(k/n)`. -/
theorem bernsteinPolynomialOnUnitInterval_eval (f : I → ℝ) (n : ℕ) (x : I) :
    eval₂ (algebraMap ℝ ℝ) x (bernsteinPolynomialOnUnitInterval f n) =
      ∑ k : Fin (n + 1), bernstein n k x * f (bernstein.z k) :=
  sorry

/-- For a continuous function, the concrete Bernstein approximation polynomial evaluates to
Mathlib's continuous-map Bernstein approximation. -/
theorem bernsteinPolynomialOnUnitInterval_eval_eq_bernsteinApproximation
    (f : C(I, ℝ)) (n : ℕ) (x : I) :
    eval₂ (algebraMap ℝ ℝ) x (bernsteinPolynomialOnUnitInterval (fun y ↦ f y) n) =
      bernsteinApproximation n f x :=
  sorry

end Bernstein
