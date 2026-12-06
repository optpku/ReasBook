/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch3.Remark_3_7_8_DivisionCost
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch3.Remark_3_7_7
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch3.Exercise_3_5_1

/-!
# Remark 3.7.8: the running time of the Division with Remainder Algorithm is `O (ℓ · (k - ℓ + 1))`

The source's remark closes the analysis of the normalized Division with Remainder Algorithm of
Fig. 3.1 (§3.3.4): "It is easily verified that the running time of the above algorithm is
`O (ℓ · (k - ℓ + 1))`". Here the dividend `a` has base-`B` digits `a 0, …, a k`, the divisor `b` has
`ℓ + 1` digits `b 0, …, b ℓ` with `b ℓ ≠ 0`, and in the normalized case treated here
`b ℓ - 1 ≥ 2 ^ (w - 1)` where `B = 2 ^ w` (Remark 3.4.1). The outer loop `i = k - ℓ, …, 0`
performs `k - ℓ + 1` iterations, and each iteration does a quotient-digit estimate, `ℓ`
multiply-subtract steps (lines 7–10), and at most two correction passes of `ℓ` steps (lines 11–17).

The reusable cost data of Fig. 3.1 — the work count, its per-iteration digit work, and the
outer-loop count — live in `Ch3.Remark_3_7_8_DivisionCost`. This target file records the labeled
source-facing entries: the concrete work model of the algorithm and the remark's big-O claim, in
the source's own digit-parameter convention. The estimate is the one-digit-at-a-time RAM accounting
of the remark, with the divisor length `ℓ + 1` held fixed and the dividend top digit index
`k → ∞`; the joint two-parameter reading is recorded as a companion under a bounded divisor length.
The estimate is stated with the source's exact `Nat` quantities cast into `ℤ`, since mathlib's
`Asymptotics.IsBigO` over `ℤ` supplies the canonical owner of the `O`-notation while `ℕ` carries no
norm instance. As in `Ch3/Remark_3_3_4.lean`, the chapter
works up to big-O estimates; the RAM running-time caveats of that remark apply here.
-/

open Filter Asymptotics

namespace Ch3

public section

/-- Remark 3.7.8 (`work model`): the work model of the normalized Division with Remainder
Algorithm of Fig. 3.1, with one unit instruction per digit operation, `(ℓ + 2) * (ℓ + 1)` digit
operations per outer-loop iteration (the `ℓ` multiply-subtract steps of lines 7–10 plus the at most
two correction passes of `ℓ` steps in lines 11–17), and `ℓ * (k - ℓ + 1)` outer-loop iterations
(`i` from `k - ℓ` down to `0`). All three components are concrete `ℕ`-valued data. -/
def divisionWithRemainderWorkModel : DivisionWithRemainderWork :=
  divisionWithRemainderWork


/-- The bound applies to the actual normalized digit-array computation in Figure 3.1. -/
theorem normalizedDivision_actual_RAM (B : ℕ) (hB : 1 < B) :
    ∃ code : ANTLocal.IntRAM.Program, ∃ C d K : ℕ, 0 < C ∧ 0 < K ∧
      ∀ as bs : List ℕ, ANT.Ch3.NormalizedDivisionInput B as bs →
        let out := ANT.Ch3.fig31Outputs B as bs
        ANTLocal.IntRAM.ComputesRawWithin code (arithmeticDigitInput as bs)
          ([(out.1.length : ℤ), (out.2.length : ℤ)] ++ out.1.map Int.ofNat ++ out.2.map Int.ofNat)
          ((K : ℝ) * bs.length * ((as.length - bs.length + 1 : ℕ) : ℝ)) C d :=
  sorry


end

end Ch3

-- Remark 3.7.8: the remark's claim is a big-O estimate, whose canonical owner in mathlib is
-- `Asymptotics.IsBigO` with explicit-constant form `Asymptotics.IsBigOWith`; the estimate is over
-- the digit parameters, so the statement uses the `atTop` filter of the chapter (`Remark 3.3.4`).
#check Asymptotics.IsBigO
#check Asymptotics.IsBigOWith
#check Asymptotics.IsTheta
#check Asymptotics.isBigO_iff'
#check Asymptotics.isBigOWith_iff

-- Remark 3.7.8: the concrete cost data of the algorithm and the labeled big-O entries. The work
-- model, its per-iteration digit work and outer-loop count, and the scale `ℓ · (k - ℓ + 1)` are
-- owned by `Ch3.Remark_3_7_8_DivisionCost`.
#check Ch3.DivisionWithRemainderWork
#check Ch3.DivisionWithRemainderWork.work
#check Ch3.divisionWithRemainderWork
#check Ch3.divisionWithRemainderWork_work_per_outer_iteration_eq
#check Ch3.divisionWithRemainderWork_outer_iteration_count_eq
#check Ch3.divisionWithRemainderWork_work_le
#check Ch3.divisionDigitScale
#check Ch3.divisionDigitScaleAt
#check Ch3.divisionDigitScale_eq_zero_of_lt
#check Ch3.divisionWithRemainderWork_isBigO
#check Ch3.divisionWithRemainderWork_isBigO_of_workCoefficient
#check Ch3.divisionWithRemainderWork_isBigO_of_bounded_length
#check Ch3.divisionDigitScaleAt_work_isBigO
