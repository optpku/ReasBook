/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch5.Proposition_5_4_1
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch5.Remark_5_4_2_SieveCost

/-!
# Proposition 5.4.2: the sieve running-time sum `T(n)` and the `O(n · len(n))` bound

Source (Shoup, §5.4, the prose paragraph following Algorithm 5.4.1):

`T(n) := ∑_{k ≤ √n} 1/k` and, estimating by an integral,

`T(n) = ∑_{k = 1}^{⌊√n⌋} 1/k = ∫_1^{⌊√n⌋} dy/y + O(1) ∼ (1/2) log n`.

This implies an `O(n · len(n))` bound on the running time of the algorithm.

The source does not number this paragraph; `Proposition 5.4.2` is the internal label and is kept
verbatim below. All formal owners already exist: `PrimeSieveTime.sumRecip` is the concrete datum
`T(n)`, the displayed formula is owned by `Ch5.Proposition_5_4_1`, and the `O(n · len(n))`
conclusion by `Ch5.Remark_5_4_2_SieveCost`, where `len(n)` is the bit length `Nat.size n`.
This file therefore records a labeled `#check` reuse block and introduces no new declarations.
Each `#check` is preceded by a block comment beginning with the verbatim source label. The
exact-range clause uses the existing `PrimeSieveTime.sumRecip_eq_sum_Icc` bridge.
-/

@[expose] public section

open scoped Asymptotics

/- Proposition 5.4.2 (1): the sieve running-time sum is `T(n) = ∑_{k ≤ √n} 1/k`, formalized as
the harmonic sum at `⌊√n⌋` via `PrimeSieveTime.sumRecip`. -/
#check PrimeSieveTime.sumRecip

/- Proposition 5.4.2 (2), exact range: `T(n) = ∑_{k = 1}^{⌊√n⌋} 1/k` with the book's literal
range, via `PrimeSieveTime.sumRecip_eq_sum_Icc`. -/
#check PrimeSieveTime.sumRecip_eq_sum_Icc

/- Proposition 5.4.2 (3), integral estimate: `T(n) = ∫_1^{⌊√n⌋} dy/y + O(1)`, i.e.
`T(n) - log ⌊√n⌋ =O[atTop] 1`, via `PrimeSieveTime.sumRecip_sub_log_isBigO_one`. -/
#check PrimeSieveTime.sumRecip_sub_log_isBigO_one

/- Proposition 5.4.2 (4), main asymptotic: `T(n) ∼ (1/2) log n`, via
`PrimeSieveTime.sumRecip_isEquivalent_half_log`. -/
#check PrimeSieveTime.sumRecip_isEquivalent_half_log

/- Proposition 5.4.2 (5), one-sided reading: `T(n) =O[atTop] log n`, via
`PrimeSieveTime.sumRecip_isBigO_log`. -/
#check PrimeSieveTime.sumRecip_isBigO_log

/- Proposition 5.4.2 (6), ratio reading: `T(n) / ((1/2) log n) ⟶ 1`, via
`PrimeSieveTime.sumRecip_tendsto_ratio`. -/
#check PrimeSieveTime.sumRecip_tendsto_ratio

/- Proposition 5.4.2 (7), sieve cost: `n · T(n) =O[atTop] n · len(n)` with
`len(n) = Nat.size n`, via `PrimeSieveTime.kernelCost_isBigO`. -/
#check PrimeSieveTime.kernelCost_isBigO

end

-- The harmonic estimate now bounds the executed initialization, flag tests and writes.
#check PrimeSieveTime.sieveWork_le_kernelCost
#check PrimeSieveTime.sieveWork_isBigO
