/-
Authors: Yankun Wang
-/

module

public import Mathlib.Data.Int.Lemmas
public import Mathlib.Order.Interval.Set.Basic
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.NumberTheory.EuclideanDivision
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.NumberTheory.EuclideanDivisionExtensions

/-!
# Remark 1.1.2 (repeated subtraction lands in `[0, b)`)

The source (with `b > 0`, per the division-with-remainder property Theorem 1.1.5) says:
starting with `a`, subtract `b` while the current value is at least `b` (or add `b` while it is
negative) until the current value lies in `[0, b)`. Each step replaces `t` by `t - b` or `t + b`,
so after `a / b` steps (a negative count meaning the corresponding number of additions) the
current value is `a - b * (a / b)`, which is exactly the mathlib remainder `a % b`.

The reusable facts are owned by `ReasLib.NumberTheory.EuclideanDivision`.
-/

public section

/-
Remark 1.1.2: for `a b : ℤ` with `0 < b`, the repeated subtraction (or addition) process
reaches `a % b = a - b * (a / b)`.
-/
#check (Int.emod_eq_sub_mul_ediv : ∀ (a b : ℤ), 0 < b → a % b = a - b * (a / b))

/-
Remark 1.1.2: the value reached, `a % b`, lies in the interval `[0, b)` when `0 < b`.
-/
#check (Int.emod_mem_Ico : ∀ (a b : ℤ), 0 < b → a % b ∈ Set.Ico 0 b)

end

@[expose] public section
namespace Int

#check Int.remainderByRepeatedSteps

#check Int.remainderByRepeatedSteps_first_arrival
end Int
