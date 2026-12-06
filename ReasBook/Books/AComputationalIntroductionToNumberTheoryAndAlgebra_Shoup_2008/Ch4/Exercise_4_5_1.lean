/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch4.Remark_4_6_2
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch4.Exercise_4_5_2_EEA

/-!
# Exercise 4.5.1 (source §4.5): the extended Euclidean algorithm table notation `EEA(a, b)`

Source passage (Shoup, §4.5):

> "For integers `a, b`, with `a ≥ b ≥ 0`, let us define
> `EEA(a, b) := (r i, s i, t i)_{i=0}^{λ+1}`, where `r i`, `s i`, and `t i`, for
> `i = 0, …, λ + 1`, are defined as in Theorem 4.3."

The passage introduces only notation for the table of the extended Euclidean algorithm. The
project represents `EEA(n, b)` by `ReconstructionState n b` only on the strict range `0 < b < n`,
where it carries the column data `r`, `s`, `t` and the Bézout identity
`r i = n * s i + b * t i`. It does not model the source's boundary rows `r 0 = n`, `s 0 = 1`,
`t 0 = 0`, `s 1 = 0`, `t 1 = 1`, or the terminal remainder `r (λ + 1) = 0`, and it does not cover
the source's boundary `a = b = 0`. The labeled block below records that partial reuse.
-/

/-! ## Exercise 4.5.1: the notation `EEA(a, b)` -/

/- Exercise 4.5.1 (table notation). The source's `EEA(a, b) = (r i, s i, t i)_{i=0}^{λ+1}` for
`a ≥ b ≥ 0` is represented by `ReconstructionState a b` only on the range `0 < b < a`, carrying
the columns `r`, `s`, `t` and the Bézout identity. It does not model the source's boundary rows
`r 0 = a`, `s 0 = 1`, `t 0 = 0`, `s 1 = 0`, `t 1 = 1`, `r (λ + 1) = 0`, nor the case `a = b = 0`.
`Int.CrossingIndex` (Theorem 4.7) and `RationalReconstruction.byProducts` (Remark 4.6.2) are
contextual downstream anchors, not part of this notation block. This is a canonical-reuse entry,
so it is a check-only block rather than a declaration. -/
#check ReconstructionState
#check @Int.CrossingIndex
#check RationalReconstruction.byProducts
