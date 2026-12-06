/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Polynomial.Eval.Degree
public import Mathlib.Data.List.Basic
public import Mathlib.Data.List.Range

open Polynomial Finset List

/-!
# Horner's rule for evaluating a polynomial at an element (source §17.1, Exercise 17.2)

Shoup's Exercise 17.2 (locator `Exercise 17.1.3`) evaluates
`g = ∑_{i=0}^{k-1} aᵢ Xⁱ` at `x ∈ R` by the loop

> `y ← 0_R`; for `i` from `k - 1` down to `0` do `y ← yx + aᵢ`; output `y`.

This module owns the explicit data of that method, as `Type`-valued computations built from
`List.foldr` and `Polynomial.C`/`X`, so that the source-facing file can state correctness and the
exact operation counts without hiding anything behind a proof obligation:

* `evalHornerList x a = a.foldr (fun aᵢ y ↦ y * x + aᵢ) 0`, the Horner loop over `a`;
* `hornerPoly a = ∑_{i < a.length} C (aᵢ) · Xⁱ`, the source's `g`;
* `hornerSteps x a`, the explicit operation schedule of the loop in descending index order: one
  pair `(y * x, aᵢ)` per listed coefficient, together with the counts
  `hornerMultiplications x a` and `hornerAdditions x a` of `R`-operations in that schedule;
* `evalHornerList_cons` / `evalHornerList_eq_foldl`, the loop step and its forward spelling;
* `hornerPoly_eval`, the expansion of `g(x)`;
* `evalHornerList_hornerPoly`, the correctness bridge.
-/

public section

namespace PolyQuotient

universe u

variable {R : Type u} [CommSemiring R]

/-- Shoup's `i`-th coefficient of the coefficient list `a`, read as a function `ℕ → R` by taking
zeros beyond the end of `a`; `aᵢ` for `i < a.length`. -/
def hornerCoeff (a : List R) (i : ℕ) : R :=
  a[i]?.getD 0

/-- Horner's rule: starting from the accumulator `0_R`, process the coefficients
`aₖ₋₁, …, a₀` of `a` by `y ← y * x + aᵢ`, one multiplication and one addition in
`R` per listed coefficient. -/
def evalHornerList (x : R) (a : List R) : R :=
  a.foldr (fun aᵢ y ↦ y * x + aᵢ) 0

/-- The source's polynomial `g = ∑_{i=0}^{k-1} aᵢ Xⁱ`, formed from the coefficient list `a` of
length `k = a.length`. -/
noncomputable def hornerPoly (a : List R) : R[X] :=
  ∑ i ∈ range a.length, C (hornerCoeff a i) * X ^ i

/-- The operation schedule of Horner's rule on the coefficient list `a` at the element `x`,
written in the loop's execution order `i = k - 1, …, 0`. Each listed coefficient contributes the
pair `(y * x, aᵢ)` of the single multiplication `y ← y * x` and the single addition
`y ← y * x + aᵢ` in `R`, where `y` is the accumulator reached before that step. Initially the
accumulator is `0_R`; the final accumulator is the output. The schedule is returned reversed so
that its head is the first executed step. -/
def hornerSteps (x : R) : List R → List (R × R)
  | [] => []
  | aᵢ :: as => hornerSteps x as ++ [(evalHornerList x as * x, aᵢ)]

/-- Defining equation of the Horner operation schedule on a nonempty coefficient list: the schedule
of `aᵢ :: as` is the schedule of the tail `as` followed by the final step
`(evalHornerList x as * x, aᵢ)`. -/
theorem hornerSteps_cons (x aᵢ : R) (as : List R) :
    hornerSteps x (aᵢ :: as) = hornerSteps x as ++ [(evalHornerList x as * x, aᵢ)] :=
  sorry

/-- Using the recorded multiplication operands `p.1` and added coefficients `p.2` of the schedule,
running it from `0_R` outputs the Horner value: the schedule's entries are exactly the source's
loop updates `y ← yx + aᵢ`. -/
theorem hornerSteps_acc (x : R) (a : List R) :
    (hornerSteps x a).foldl (fun y p ↦ p.1 + p.2) 0 = evalHornerList x a :=
  sorry

/-- The number of multiplications in `R` performed by Horner's rule on the coefficient list `a` at
`x`: the length of the first coordinates of the explicit step schedule `hornerSteps x a`. -/
def hornerMultiplications (x : R) (a : List R) : ℕ :=
  ((hornerSteps x a).map Prod.fst).length

/-- Defining equation of the Horner multiplication count: it is the length of the list of
multiplication operands `y * x` recorded in the step schedule. -/
theorem hornerMultiplications_def (x : R) (a : List R) :
    hornerMultiplications x a = ((hornerSteps x a).map Prod.fst).length :=
  sorry

/-- The number of additions in `R` performed by Horner's rule on the coefficient list `a` at `x`:
the length of the second coordinates of the explicit step schedule `hornerSteps x a`. -/
def hornerAdditions (x : R) (a : List R) : ℕ :=
  ((hornerSteps x a).map Prod.snd).length

/-- Defining equation of the Horner addition count: it is the length of the list of added
coefficients `aᵢ` recorded in the step schedule. -/
theorem hornerAdditions_def (x : R) (a : List R) :
    hornerAdditions x a = ((hornerSteps x a).map Prod.snd).length :=
  sorry

/-- The step schedule has one entry per listed coefficient, so it performs `k = a.length` loop
iterations, each one multiplication and one addition in `R`. -/
theorem hornerSteps_length (x : R) (a : List R) : (hornerSteps x a).length = a.length :=
  sorry

/-- The step schedule's entries are exactly the source's Horner steps: for `i < a.length`, the
`i`-th executed step multiplies by `x` and adds the coefficient `a` at index `a.length - 1 - i`. -/
theorem hornerSteps_get (x : R) (a : List R) {i : ℕ} (hi : i < a.length) :
    (hornerSteps x a)[i]?.map Prod.snd = a[a.length - 1 - i]? :=
  sorry

/-- The first coordinate of each scheduled step is the accumulator before it multiplied by `x`:
for `i < a.length`, the multiplication operand at step `i` is the Horner value of the coefficients
processed after step `i`, times `x`. -/
theorem hornerSteps_get_fst (x : R) (a : List R) {i : ℕ} (hi : i < a.length) :
    (hornerSteps x a)[i]?.map Prod.fst
      = some (evalHornerList x (a.drop (i + 1)) * x) :=
  sorry

/-- `hornerPoly a` has coefficient `aᵢ` in degree `i` for `i < a.length`. -/
theorem hornerPoly_coeff (a : List R) {i : ℕ} (hi : i < a.length) :
    (hornerPoly a).coeff i = hornerCoeff a i :=
  sorry

/-- Coefficients of `hornerPoly a` vanish beyond the degree range: for `a.length ≤ n`,
`(hornerPoly a).coeff n = 0`. -/
theorem hornerPoly_coeff_of_length_le (a : List R) {n : ℕ} (hn : a.length ≤ n) :
    (hornerPoly a).coeff n = 0 :=
  sorry

/-- The loop step of Horner's rule on a nonempty coefficient list: with head `a` and tail `as`,
the value is the value of the tail, multiplied by `x` and incremented by `a`. -/
theorem evalHornerList_cons (x a : R) (as : List R) :
    evalHornerList x (a :: as) = evalHornerList x as * x + a :=
  sorry

/-- The forward (iterative) spelling of the reverse loop: Horner's rule is the left fold
`y ↦ y * x + aᵢ` over the coefficient list in order, starting at `0_R`. -/
theorem evalHornerList_eq_foldl (x : R) (a : List R) :
    evalHornerList x a = a.foldl (fun y aᵢ ↦ y * x + aᵢ) 0 :=
  sorry

/-- The empty coefficient list case, the source's `k = 0`: the loop outputs `0_R`. -/
theorem evalHornerList_nil (x : R) : evalHornerList x [] = 0 :=
  sorry

/-- The number of multiplications is the number of listed coefficients, `k = a.length`. -/
theorem hornerMultiplications_eq (x : R) (a : List R) :
    hornerMultiplications x a = a.length :=
  sorry

/-- The number of additions is the number of listed coefficients, `k = a.length`. -/
theorem hornerAdditions_eq (x : R) (a : List R) :
    hornerAdditions x a = a.length :=
  sorry

/-- Expansion of the source's polynomial at `x`: `g(x) = ∑_{i < a.length} aᵢ xⁱ`. -/
theorem hornerPoly_eval (a : List R) (x : R) :
    (hornerPoly a).eval x = ∑ i ∈ range a.length, hornerCoeff a i * x ^ i :=
  sorry

/-- Correctness bridge: the Horner fold evaluated at `x` equals the value of the source polynomial
`g = hornerPoly a` at `x`. -/
theorem evalHornerList_hornerPoly (x : R) (a : List R) :
    evalHornerList x a = (hornerPoly a).eval x :=
  sorry

end PolyQuotient

end
