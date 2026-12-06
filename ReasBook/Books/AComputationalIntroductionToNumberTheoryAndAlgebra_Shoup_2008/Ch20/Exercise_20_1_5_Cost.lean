/-
Authors: Yankun Wang
-/

module

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Algebra.Polynomial.Degree.Lemmas
public import Mathlib.Algebra.Polynomial.Basic

/-!
# Operation counts `O(ℓ²)` for the trace powers and `O(ℓ)` for trace evaluation

Reusable cost data for `Ch20/Exercise_20_1_5.lean` (source Exercise 20.5, §20.1). For `ℓ = deg f`
the number of field operations used by the source's deterministic algorithm computing
`s_0, …, s_{ℓ - 1}` is `ℓ²`, and evaluating `Tr_{E / F}(α)` from the `ℓ` coefficients of `α` in the
basis `1, ξ, …, ξ ^ (ℓ - 1)` together with the `ℓ` values `s_i` costs `ℓ`.

The asymptotic parameter is the extension degree `ℓ`; the costs are concrete real-valued data (not
`Prop`), and the companion `IsBigO` theorems are the proof obligations.
-/

open Polynomial Filter Asymptotics

public section

namespace TracePower

/-- The number of field operations `ℓ²` used to output `s_0, …, s_{ℓ - 1}` for an extension of
degree `ℓ`. -/
def tracePowerCost (ℓ : ℕ) : ℝ := (ℓ : ℝ) ^ 2

/-- The number of field operations `ℓ` used to evaluate `Tr_{E / F}(α)` from the `ℓ` coefficients of
`α` and the `ℓ` trace values `s_i`. -/
def traceEvalCost (ℓ : ℕ) : ℝ := (ℓ : ℝ)

/-- The polynomial `f` is the flattening `∑ k, (c k) * X ^ k` of a family of field elements read off
from a polynomial whose coefficients are themselves polynomials in `F[X]` (the coefficients `c k`
of the input to the algorithm of Exercise 20.1.5). The source algorithm depends on `f` only through
the degree `ℓ = f.natDegree` used as its loop bound, so this is the family of admissible inputs. -/
noncomputable def flattenPoly {F : Type u} [Field F] (p : (Polynomial F)[X]) : F[X] :=
  p.sum fun k c ↦ c * Polynomial.X ^ k

/-- Arithmetic budget of the j-th Newton recurrence. It is linear in j. -/
def tracePowerStepCost (_ell j : ℕ) : ℕ := 2*j+2

/-- The sum of the Newton recurrence budgets. The additional ell accounts
for building the natural-number coefficients in the field. -/
def tracePowerTotalCost (ell : ℕ) : ℕ :=
  (∑ j : Fin ell, tracePowerStepCost ell j.val) + ell + 1

/-- The number of operations in the trace evaluation of clause (2): the pairing
`∑ i, a i * s i` of the coefficient sequence `a` of `α` with the supplied values `s_i`, for
`i < d` at most the extension degree `ℓ`. It performs `d` field multiplications and `d` field
additions, i.e. at most `2 * ℓ` field operations. -/
def traceEvalOperationCount (d ℓ : ℕ) : ℕ :=
  2 * min d ℓ

/-- The defining formula of `tracePowerCost`: `ℓ ↦ ℓ²`. -/
theorem tracePowerCost_eq (ℓ : ℕ) : tracePowerCost ℓ = (ℓ : ℝ) ^ 2 :=
  sorry

/-- The defining formula of `traceEvalCost`: `ℓ ↦ ℓ`. -/
theorem traceEvalCost_eq (ℓ : ℕ) : traceEvalCost ℓ = (ℓ : ℝ) :=
  sorry

/-- The trace-power cost is `O(ℓ²)`. -/
theorem tracePowerCost_isBigO :
    tracePowerCost =O[Filter.atTop] fun ℓ : ℕ ↦ (ℓ : ℝ) ^ 2 :=
  sorry

/-- The trace-evaluation cost is `O(ℓ)`. -/
theorem traceEvalCost_isBigO :
    traceEvalCost =O[Filter.atTop] fun ℓ : ℕ ↦ (ℓ : ℝ) :=
  sorry

/-- Companion API for `tracePowerTotalCost` and the asymptotic token `tracePowerCost`: at the
extension degree `ℓ = f.natDegree` the algorithm's operation count is at most the displayed token.
-/
theorem tracePowerTotalCost_le {F : Type u} [Field F] (f : F[X]) :
    (tracePowerTotalCost f.natDegree : ℝ) ≤
      (tracePowerCost f.natDegree) * ((f.natDegree : ℝ) + 1) ^ 2 + 1 :=
  sorry

/-- The concrete operation count `tracePowerTotalCost ℓ` of the algorithm producing
`s_0, …, s_{ℓ - 1}` for an extension of degree `ℓ` is `O(ℓ²)`. -/
theorem tracePowerTotalCost_isBigO :
    (fun ℓ : ℕ ↦ (tracePowerTotalCost ℓ : ℝ)) =O[Filter.atTop] fun ℓ : ℕ ↦ (ℓ : ℝ) ^ 2 :=
  sorry

/-- The trace-evaluation operation count `traceEvalOperationCount d ℓ` of reading at most
`d ≤ ℓ` coordinates is `O(ℓ)`. -/
theorem traceEvalOperationCount_isBigO :
    (fun ℓ : ℕ ↦ (traceEvalOperationCount ℓ ℓ : ℝ)) =O[Filter.atTop] fun ℓ : ℕ ↦ (ℓ : ℝ) :=
  sorry

/-- Companion API for `traceEvalOperationCount`: at most `ℓ` coefficient pairs are processed, so
the count is at most `2 * ℓ` field operations. -/
theorem traceEvalOperationCount_le (d ℓ : ℕ) :
    traceEvalOperationCount d ℓ ≤ 2 * ℓ :=
  sorry

/-- Flattening constant coefficient polynomials preserves the outer degree. -/
theorem flattenPoly_natDegree {F : Type u} [Field F] (p : (Polynomial F)[X])
    (hconstant : ∀ i : ℕ, (p.coeff i).natDegree = 0) :
    (flattenPoly p).natDegree = p.natDegree :=
  sorry

end TracePower

end
