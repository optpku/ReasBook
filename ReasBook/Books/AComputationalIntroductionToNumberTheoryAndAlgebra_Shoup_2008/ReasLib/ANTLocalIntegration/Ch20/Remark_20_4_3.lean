/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch20.Remark_20_4_3_EqualDegreeAlgorithm
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch20.Exercise_20_5_4_Ddf
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch20.Remark_20_5_1_DdfLoop
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch3.Remark_3_3_5_PolynomialTime
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch20.Remark_20_5_1
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch20.Remark_20_5_5
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.CountedRandomFieldRAM

/-!
# Remark 20.4.3: complexity of the Cantor–Zassenhaus stages

Source Remark 20.4.3 (§20.4 "Factoring polynomials: the Cantor–Zassenhaus algorithm", Shoup,
*A Computational Introduction to Number Theory and Algebra*): the presented distinct degree
factorization is a deterministic polynomial-time algorithm, while the presented equal degree
factorization is a probabilistic algorithm that runs in expected polynomial time and whose output
is always correct.

The remark's independent clauses are exposed as separate labeled declarations: DDF determinism
(`ddf_deterministic`), polynomial growth of the uniform DDF majorant
(`ddf_opsBound_isPolynomialTime`) together with the concrete DDF cost bound
(`ddf_cost_isPolynomialTime`), and the probabilistic, expected-time, and always-correct clauses of
the equal degree stage (`equalDegree_probabilistic`, `equalDegree_expectedPolynomialTime`). The
always-correct clause is split atomically into per-execution success
(`equalDegree_always_correct_output`) and correctness of the produced factorization
(`equalDegree_always_correct`), both read off from `EqualDegreeAlgorithm.output_correct'`; the
factor-set carrier of the output is exposed by the bridge `equalDegree_factorization_eq`.

The concrete DDF computation is the main loop `EdFComplexity.ddfStepMod` (iterated
`EdFComplexity.ddfLoopLength D` times by `EdFComplexity.ddfRun` and read off as
`EdFComplexity.ddfFactorList`). Its operation count is explicit: `EdFComplexity.ddfStepCost`
counts the `q`-th-powering and gcd step of one iteration as `2 · natDegree f · Nat.size q`,
`EdFComplexity.ddfCost` sums it over the executed iterations, and `EdFComplexity.ddfOps` adds the
output step; the uniform majorant `EdFComplexity.ddfOpsBound` is proved to bound it in
`EdFComplexity.ddfOps_isBoundedBy`. The deterministic DDF execution model
`EdFComplexity.ddfExecution` runs that computation in exactly `ddfOps` operations. The bundled
equal-degree algorithm owner is `EdFComplexity.EqualDegreeAlgorithm` in
`Ch20.Remark_20_4_3_EqualDegreeAlgorithm`.

Conventions: the DDF running time is measured in these operation units as a function of the input
degree `natDegree f` (inputs of size `n` being those with `D.f.natDegree ≤ n`), and the polynomial
growth class is `Ch3.IsPolynomialTime`. The equal-degree algorithm instead carries its own
explicit size function `A.size`, the expected-time predicate
`ProbabilisticAlgorithm.Algorithm.RunsInExpectedPolynomialTime` of the Ch9 carrier, and
per-execution correctness of its output.
-/

open Polynomial

public section

universe u

namespace EdFComplexity

variable {F : Type u} [Field F] [Fintype F] [DecidableEq F[X]]

/-- The majorant `EdFComplexity.ddfOpsBound · q = (2 · n · Nat.size q + 1) · (2 · n + 2)` grows
polynomially in the degree bound `n` (coefficients may depend on `Nat.size q`);
`Ch3.IsPolynomialTime` takes a unary function. -/
theorem ddf_opsBound_isPolynomialTime (q : ℕ) :
    Ch3.IsPolynomialTime (fun n ↦ ddfOpsBound n q) :=
  sorry

/-- Remark 20.4.3 (1): the distinct degree factorization procedure is deterministic:
`(EdFComplexity.ddfExecution |F| D).IsDeterministic`. -/
theorem ddf_deterministic (D : DdfLoop F) :
    (ddfExecution (Fintype.card F) D).IsDeterministic :=
  ddfExecution_isDeterministic (Fintype.card F) D

/-- Remark 20.4.3 (2): the distinct degree factorization procedure runs in polynomial time: for
every input `D` of degree at most `n`, its operation count `EdFComplexity.ddfOps |F| D` is bounded
by the degree-polynomial majorant `EdFComplexity.ddfOpsBound n |F|`. -/
theorem ddf_cost_isPolynomialTime (D : DdfLoop F) (n : ℕ) (hdeg : D.f.natDegree ≤ n) :
    ddfOps (Fintype.card F) D ≤ ddfOpsBound n (Fintype.card F) :=
  ddfOps_isBoundedBy (Fintype.card F) D n hdeg

omit [Fintype F] [DecidableEq F[X]] in
/-- Remark 20.4.3 (3): the equal degree factorization procedure is probabilistic:
`¬ A.algorithm.IsDeterministic`. -/
lemma equalDegree_probabilistic {f : F[X]} {ℓ k r : ℕ}
    {I : EqualDegreeInput f ℓ k r} (A : EqualDegreeAlgorithm I) :
    ¬ A.algorithm.IsDeterministic :=
  A.not_isDeterministic

omit [Fintype F] [DecidableEq F[X]] in
/-- Remark 20.4.3 (4): the equal degree factorization procedure runs in expected polynomial time
with respect to its size function: `A.algorithm.RunsInExpectedPolynomialTime A.size`. -/
lemma equalDegree_expectedPolynomialTime {f : F[X]} {ℓ k r : ℕ}
    {I : EqualDegreeInput f ℓ k r} (A : EqualDegreeAlgorithm I) :
    A.algorithm.RunsInExpectedPolynomialTime A.size :=
  A.runsInExpectedPolynomialTime'

omit [Fintype F] [DecidableEq F[X]] in
/-- Remark 20.4.3 (5) (1): the equal degree factorization procedure always reports success: on
every input `I'` and every execution path `ω`, `A.algorithm.output I' ω = true`. -/
lemma equalDegree_always_correct_output {f : F[X]} {ℓ k r : ℕ}
    {I : EqualDegreeInput f ℓ k r} (A : EqualDegreeAlgorithm I) :
    ∀ (I' : EqualDegreeInput f ℓ k r) (ω : A.algorithm.Ω I'), A.algorithm.output I' ω = true :=
  fun I' ω ↦ (A.output_correct' I' ω).1

omit [Fintype F] [DecidableEq F[X]] in
/-- Remark 20.4.3 (5) (2): the produced output is always correct: on every input `I'` the computed
factorization is the input's factor set `(A.equalDegreeFactorization I').carrier = I'.factors`. -/
lemma equalDegree_always_correct {f : F[X]} {ℓ k r : ℕ}
    {I : EqualDegreeInput f ℓ k r} (A : EqualDegreeAlgorithm I) :
    ∀ I' : EqualDegreeInput f ℓ k r, (A.equalDegreeFactorization I').carrier = I'.factors :=
  A.factorization_eq

omit [Fintype F] [DecidableEq F[X]] in
/-- Bridge companion: the produced factorization on `I'` is the input's factor set `f₁, …, f_r`. -/
lemma equalDegree_factorization_eq {f : F[X]} {ℓ k r : ℕ}
    {I : EqualDegreeInput f ℓ k r} (A : EqualDegreeAlgorithm I)
    (I' : EqualDegreeInput f ℓ k r) :
    (A.equalDegreeFactorization I').carrier = I'.factors :=
  A.output_eq_factors I'

end EdFComplexity

end

@[expose] public section
open Polynomial ANTLocal.Computation
namespace ANTLocal.Ch20
theorem ddf_actual_field_execution :
    ∃ (code : FieldRAM.Program) (C : ℕ), 0 < C ∧
      ∀ (F : Type*) [Field F] [Fintype F] [DecidableEq F[X]]
        (D : EdFComplexity.DdfLoop F),
        let q := Fintype.card F
        let output := EdFComplexity.ddfFactorList q D
        ∃ out : FieldRAM.Output F, factorizationOutput out output ∧
          distinctDegreeDecomposition D.f output ∧
          FieldRAM.ComputesWithWorkspace code (polynomialInput [q] [D.f]) out
            (C * D.f.natDegree^3 * Nat.size q) (C * (D.f.natDegree+1)) := by sorry

/-- Both characteristic branches run on actual independent draws.
Only the polynomial and common degree are encoded as input. -/
theorem edf_actual_counted_field_execution :
    ∃ (code : RandomFieldRAM.Program) (C : ℕ), 0 < C ∧
      ∀ (F : Type*) [Field F] [Fintype F], ∀ (f : F[X]) (k : ℕ),
        EqualDegreeInput f k →
        CountedRandomFieldRAM.LasVegasWithin code
          (polynomialInput [ringChar F,k,Fintype.card F] [f]) (EqualDegreeOutput f k)
          (C * k * f.natDegree^2 * Nat.size (Fintype.card F))
          (C * (f.natDegree+1)^2) := by sorry

end ANTLocal.Ch20
