/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch11.Definition_11_4_1_CostBound
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch11.Definition_11_4_1
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch11.Exercise_11_4_2_PartialFactoring
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch11.Exercise_11_4_2_CostModel
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Nat.Size

/-!
# Proposition 11.4.2 (§11.2.4): running time `q^{1/2} · len(p)^{O(1)}`

Source (Shoup, §11.2.4, closing paragraph). Given a prime `p` with `p - 1` factored
as the product of the prime powers `qᵢ ^ eᵢ`, let `q := max {q₁, …, qᵣ}` be the
largest prime dividing `p - 1`. The running time of the §11.2.4 discrete-log
algorithm (reduction by `RDL`, Proposition 11.4.1, and CRT reassembly) is bounded
by `q^{1/2} · len(p)^{O(1)}`.

Formalization map. The source quantity `q` is `DiscreteLog.qMax p`, the supremum
of the factorization support of `p - 1`. The `len(p)^{O(1)}` factor is the
repository's `Nat.size`-based cost idiom; `DiscreteLog.crtCostBound p k` is the
source's explicit budget `Nat.sqrt (qMax p) * Nat.size p ^ k`, and
`DiscreteLog.costBound p (qMax p) x̂ k` is the baby-step/giant-step budget of
Exercise 11.4.2 at the same parameter `y = qMax p`, namely
`(√(qMax p) + √(x̂ / Q_p(qMax p))) · len(p)^k`. The algorithm/input carrier is
`DiscreteLog.PartialFactoringInput` with running time `DiscreteLog.Algorithm.opCost`.

Shoup's concluding sentence that the "difficulty" of discrete logarithms "is
determined by" the size of the largest prime dividing `p - 1` is informal prose
without a precise mathematical content, so it is not restated as a separate
quantitative theorem.

Labels and canonical anchors only; see the labeled `#check` block below.
-/

@[expose] public section

/-! Proposition 11.4.2 (canonical reuse). Shoup's `q := max {q₁, …, qᵣ}`, the largest
prime dividing `p - 1`, is `DiscreteLog.qMax`; `qMax_mem_factorization` records that `q`
is a prime divisor when the support is nonempty, and `qMax_le_of_mem_factorization`
records its maximality among the prime divisors of `p - 1`. The budget
`q^{1/2} · len(p)^{O(1)}` with `len = Nat.size` is `DiscreteLog.crtCostBound p k`. The
closing sentence about the "difficulty" of discrete logarithms is informal prose and is
not restated as a separate theorem. -/
#check @DiscreteLog.qMax
#check @DiscreteLog.qMax_eq
#check @DiscreteLog.qMax_mem_factorization
#check @DiscreteLog.qMax_le_of_mem_factorization
#check @DiscreteLog.crtCostBound
#check @DiscreteLog.crtCostBound_eq
#check @DiscreteLog.costBound
#check @Nat.factorization
#check @Nat.size

#check @AntStatements.Ch11.pohlig_hellman_actual_program
