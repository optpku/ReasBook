/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Polynomial.Degree.Support

/-!
# Polynomial evaluation at a point, its induced random-variable family, and the coordinate tuple

The concrete data owners behind Example 8.3.12 of the book. For a coefficient vector
`r : Fin k → F` and a point `s : F`, the source's function `ρ_s` is the evaluation

`evalAt s r = ∑ i : Fin k, r i * s ^ (i : ℕ)`,

i.e. the value at `s` of the polynomial `r 0 + r 1 X + ⋯ + r (k - 1) X ^ (k - 1)`. Given a
family `H : Fin k → Ω → F` of random coefficients, `evaluateFamily H s` is the random variable
`ρ_s(H)`, and `evalTuple s r` is the coordinate tuple `ρ (r)` of equation (8.17) at the points `s`.

These declarations are primitive and independent of any probability notion, so they live here and
are imported directly by `Ch8/Example_8_3_12.lean` and by later polynomial-evaluation items.
-/

open Polynomial

@[expose] public section

namespace ProbabilityTheory

universe u v

variable {F : Type u} {Ω : Type v} {k : ℕ}

/-- The source's function `ρ_s` of Example 8.3.12: evaluate the coefficient vector `r` at the
point `s` by `ρ_s r = ∑ i : Fin k, r i * s ^ (i : ℕ)`. -/
noncomputable def evalAt [Semiring F] (s : F) (r : Fin k → F) : F :=
  ∑ i : Fin k, r i * s ^ (i : ℕ)

/-- Formula companion of `evalAt`: the displayed sum formula for `ρ_s r`. -/
theorem evalAt_eval [Semiring F] (s : F) (r : Fin k → F) :
    evalAt s r = ∑ i : Fin k, r i * s ^ (i : ℕ) := rfl

/-- Polynomial form of `evalAt`: `ρ_s r` is the value at `s` of the polynomial
`∑ i : Fin k, C (r i) * X ^ (i : ℕ)`. -/
theorem evalAt_eq_polynomial [Semiring F] (s : F) (r : Fin k → F) :
    evalAt s r = (∑ i : Fin k, C (r i) * X ^ (i : ℕ)).eval s := by
  rw [evalAt, Polynomial.eval_finsetSum]
  simp

/-- The family `s ↦ ρ_s(H)` of the source: the random variable `ρ_s(H)` sends `ω` to
`ρ_s (fun i ↦ H i ω)`. -/
noncomputable def evaluateFamily [Semiring F] (H : Fin k → Ω → F) : F → Ω → F :=
  fun s ω ↦ evalAt s (fun i ↦ H i ω)

/-- Pointwise defining equation of `evaluateFamily`: `ρ_s(H) ω = ρ_s (H ω)`. -/
theorem evaluateFamily_apply [Semiring F] (H : Fin k → Ω → F) (s : F) (ω : Ω) :
    evaluateFamily H s ω = evalAt s (fun i ↦ H i ω) := rfl

/-- The tuple map `ρ` of equation (8.17): send the coefficient vector `r` to the tuple of values
`(ρ (s 0) r, …, ρ (s (k - 1)) r)` at the evaluation points `s`. -/
noncomputable def evalTuple [Semiring F] (s : Fin k → F) (r : Fin k → F) : Fin k → F :=
  fun j ↦ evalAt (s j) r

/-- Coordinate projection of `evalTuple`: the `j`-th entry is `ρ (s j) r`. -/
theorem evalTuple_apply [Semiring F] (s : Fin k → F) (r : Fin k → F) (j : Fin k) :
    evalTuple s r j = evalAt (s j) r := rfl

/-- Reindexing bridge for `evalTuple`: substituting `s ∘ e` for the evaluation points, with
`e : Fin k ≃ Fin k` a permutation, reindexes the tuple coordinates. -/
theorem evalTuple_finCongr [Semiring F] (s : Fin k → F) (e : Fin k ≃ Fin k) (r : Fin k → F) :
    evalTuple (fun j ↦ s (e j)) r = fun j ↦ evalTuple s r (e j) := rfl

/-- The tuple map `ρ` of equation (8.17) has trivial kernel: for `k > 0` and pairwise distinct
evaluation points `s`, the tuple `ρ (r)` vanishes exactly when the coefficient vector `r` does
(Lagrange interpolation). -/
theorem evalTuple_eq_zero_iff [Field F] {k : ℕ} (hk : 0 < k) (s : Fin k → F)
    (h_inj : s.Injective) (r : Fin k → F) :
    evalTuple s r = 0 ↔ r = 0 := sorry

/-- The map `ρ` of equation (8.17) is injective on tuples of pairwise distinct points: the
coefficient vector of a degree `< k` polynomial is determined by its values at `k` distinct
points (Lagrange interpolation). -/
theorem evalTuple_injective [Field F] {k : ℕ} (hk : 0 < k) (s : Fin k → F)
    (h_inj : s.Injective) : Function.Injective (evalTuple s) := sorry

/-- The map `ρ` of equation (8.17) is a bijection: on the finite product `F ^ k = Fin k → F` the
tuple map is a self-map, so the Lagrange-interpolation injectivity `evalTuple_injective` upgrades
to bijectivity. No cardinality equality between `F` and `k` is needed; the source's `p ≥ k` only
guarantees that `k` distinct evaluation points exist. -/
theorem evalTuple_bijective [Field F] [Finite F] (hk : 0 < k) (s : Fin k → F)
    (h_inj : s.Injective) : Function.Bijective (evalTuple s) := sorry

end ProbabilityTheory
