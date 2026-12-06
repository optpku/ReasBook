/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch20.Exercise_20_1_5_TracePower
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch20.Exercise_20_1_5_Cost
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.FieldTheory.Finite.Trace
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.PolynomialEncoding

/-!
# Exercise 20.1.5: trace values `Tr_{E/F}(ξ ^ j)` and `O(ℓ)` trace evaluation

Statement entry for the pipeline item labeled `Exercise 20.1.5` (printed as Exercise 20.5 of Shoup,
*A Computational Introduction to Number Theory and Algebra*, §20.1 "Tests for and constructing
irreducible polynomials"). Setup: `f ∈ F[X]` is a monic irreducible polynomial of degree `ℓ` over a
finite field `F`, `E := F[X]/(f)`, and `ξ := [X]_f ∈ E`. The exercise has two independent clauses,
stated atomically below.

1. A deterministic algorithm taking `f` as input computes the values
   `s_j := Tr_{E/F}(ξ ^ j) ∈ F` for `j = 0, …, ℓ - 1` using `O(ℓ²)` operations in `F`.
2. Given an arbitrary `α ∈ E` together with the values `s_0, …, s_{ℓ - 1}`, one computes
   `Tr_{E/F}(α) = ∑ i, a i * s_i` from the `ℓ` coefficients `a` of `α` in `1, ξ, …, ξ^(ℓ-1)`
   using just `O(ℓ)` operations in `F`.

The concrete datum `s_j` is the reusable owner `TracePower.tracePower`, the source's operation
counts are the token `TracePower.tracePowerCost ℓ = ℓ²`, while the algorithm's own field-operation
count is `TracePower.tracePowerTotalCost ℓ` and the actual pairing count is
`TracePower.traceEvalOperationCount ℓ ℓ` (`Ch20.Exercise_20_1_5_Cost`). Clause 2's correctness is
`TracePower.trace_eq_sum_coeff_tracePower` in `Ch20.Exercise_20_1_5_TracePower`, applied to the
power-basis coefficients `TracePower.traceEvalCoeffs f hf α`. The asymptotic parameter is the
extension degree `ℓ`; the labelled theorems state the output specification with the concrete data
`TracePower.tracePowerOutput`, the degree-indexed `O(ℓ²)` bound for `tracePowerTotalCost`, the trace
evaluation pairing with a supplied family `s : Fin ℓ → F` equal to `tracePowerOutput f`, and the
degree-indexed `O(ℓ)` bound for the concrete pairing count `traceEvalOperationCount ℓ ℓ`.
-/

open Polynomial Filter Asymptotics
open scoped Polynomial BigOperators

public section

namespace TracePower

/-! Canonical anchors behind the statement: the source's `E := F[X]/(f)` is mathlib's quotient
`AdjoinRoot F f`, the source's `ξ := [X]_f` is the generator `AdjoinRoot.root f` (with
`AdjoinRoot.mk f X = AdjoinRoot.root f`), the source's `ℓ := deg f` is `f.natDegree` (as
`AdjoinRoot.powerBasis_dim` records), the source's `Tr_{E/F}` is the canonical `F`-linear map
`Algebra.trace F (AdjoinRoot f)`, the source's §19.4 formula
`Tr_{E/F}(α) = ∑_{i<ℓ} α ^ q ^ i` is `FiniteField.algebraMap_trace_eq_sum_pow`, and the source's
`s_j` is `TracePower.tracePower`. The trace-power owner and the concrete costs are checked as
well. -/
#check @AdjoinRoot
#check @AdjoinRoot.root
#check @AdjoinRoot.mk_X
#check @AdjoinRoot.powerBasis_dim
#check @Algebra.trace
#check @Algebra.trace_algebraMap
#check @FiniteField.algebraMap_trace_eq_sum_pow
#check @Irreducible.natDegree_pos
#check @TracePower.tracePower
#check @TracePower.tracePowerCost
#check @TracePower.traceEvalCost
#check @TracePower.tracePowerOutput
#check @TracePower.traceEvalCoeffs
#check @TracePower.tracePowerTotalCost

/-- Exercise 20.1.5 (1): the deterministic algorithm of the exercise takes as input a monic
irreducible `f ∈ F[X]` of degree `ℓ = f.natDegree` over a finite field `F` and produces the values
`s_j := Tr_{E/F}(ξ ^ j) ∈ F` for `j = 0, …, ℓ - 1` using `O(ℓ²)` operations in `F`. The growth
claim is stated as `ℓ` grows: the algorithm's concrete field-operation count, viewed as the
function `ℓ ↦ tracePowerTotalCost ℓ` of the extension degree, is `O(ℓ²)`. Here
`E = AdjoinRoot F f`, `ξ = AdjoinRoot.root f`, and
`Tr_{E/F} = Algebra.trace F (AdjoinRoot f)`; the output itself is `tracePowerOutput f`, and the
fixed-degree estimate is the unlabelled companion `tracePowerTotalCost_le`. -/
theorem exercise_20_1_5_tracePowerCost_isBigO {F : Type u} [Field F] :
    (fun ℓ : ℕ ↦ (tracePowerTotalCost ℓ : ℝ)) =O[atTop] fun ℓ : ℕ ↦ (ℓ : ℝ) ^ 2 :=
  sorry

theorem exercise_20_1_5_tracePowerOutput_spec {F : Type u} [Field F]
    {f : F[X]} (hf : f.Monic) (hirr : Irreducible f) :
    ∀ j : Fin f.natDegree, tracePowerOutput f j = Algebra.trace F (AdjoinRoot f)
      ((AdjoinRoot.root f) ^ (j : ℕ)) :=
  sorry

/-- Exercise 20.1.5 (2): given an arbitrary `α ∈ E` over a finite field `F`, with `f` monic
irreducible of degree `ℓ`, together with the `Fin ℓ`-indexed output `s = tracePowerOutput f` of
clause (1), one computes `Tr_{E/F}(α)` as the pairing of the `ℓ` coefficients of `α` in the power
basis `1, ξ, …, ξ ^ (ℓ - 1)` with the supplied values: for any `s : Fin ℓ → F` with
`s = tracePowerOutput f`, one has `Tr_{E/F}(α) = ∑ i, traceEvalCoeffs f hf α i * s i`. -/
theorem exercise_20_1_5_traceEval_spec {F : Type u} [Field F] [Finite F] {f : F[X]}
    (hf : f.Monic) (hirr : Irreducible f) (α : AdjoinRoot f) (s : Fin f.natDegree → F)
    (hs : s = tracePowerOutput f) :
    Algebra.trace F (AdjoinRoot f) α = ∑ i, traceEvalCoeffs f hf α i * s i :=
  sorry

/-- Exercise 20.1.5 (2): the trace evaluation of clause (2) uses just `O(ℓ)` operations in `F`.
The concrete pairing count `traceEvalOperationCount ℓ ℓ` — the multiplications and additions in
`∑ i, traceEvalCoeffs f hf α i * s i` over at most `ℓ = f.natDegree` coefficient pairs — is `O(ℓ)`
as the extension degree grows. -/
theorem exercise_20_1_5_traceEvalCost_isBigO :
    (fun ℓ : ℕ ↦ (traceEvalOperationCount ℓ ℓ : ℝ)) =O[atTop] fun ℓ : ℕ ↦ (ℓ : ℝ) :=
  sorry

end TracePower

end


@[expose] public section
open Polynomial ANTLocal.Computation

namespace TracePower

/-- Newton's identities give the powers of the roots' traces from the monic
input coefficients. No division is needed, including when j vanishes in F. -/
noncomputable def traceNewtonValues {F : Type*} [Field F] (f : F[X]) : List F :=
  let ell := f.natDegree
  if ell = 0 then [] else
    (List.range (ell-1)).foldl (fun values j ↦
      let m : ℕ := j+1
      let next := -(m : F) * f.coeff (ell-m) -
        ∑ i ∈ Finset.range (m-1), f.coeff (ell-(i+1)) * values.getD (m-(i+1)) 0
      values ++ [next]) [(ell : F)]

theorem trace_newton_values_correct {F : Type*} [Field F] [Fintype F] (f : F[X])
    (hf : f.Monic) (hi : Irreducible f) :
    traceNewtonValues f = List.ofFn (tracePowerOutput f) := by sorry

/-- A finite program implements the Newton recurrence and charges its field
operations against the sum of the recurrence budgets. -/
theorem trace_newton_field_program :
    ∃ (code : FieldRAM.Program) (C : ℕ), 0 < C ∧
      ∀ (F : Type*) [Field F] [Fintype F] (f : F[X]), f.Monic → Irreducible f →
        ∃ out : FieldRAM.Output F, out.naturals = [] ∧ out.fields = traceNewtonValues f ∧
          FieldRAM.ComputesWithWorkspace code (polynomialInput [] [f]) out
            (C * tracePowerTotalCost f.natDegree) (C * (f.natDegree+1)) := by sorry

/-- The second algorithm is a dot product in the power basis. -/
theorem trace_dot_product_field_program :
    ∃ (code : FieldRAM.Program) (C : ℕ), 0 < C ∧
      ∀ (F : Type*) [Field F] [Fintype F] (f : F[X]) (hf : f.Monic)
        (alpha : AdjoinRoot f), Irreducible f →
        ∃ out : FieldRAM.Output F, out.naturals = [] ∧
          out.fields = [Algebra.trace F (AdjoinRoot f) alpha] ∧
          FieldRAM.ComputesWithWorkspace code
            ⟨[f.natDegree], List.ofFn (traceEvalCoeffs f hf alpha) ++ traceNewtonValues f⟩
            out (C * f.natDegree) C := by sorry

end TracePower
