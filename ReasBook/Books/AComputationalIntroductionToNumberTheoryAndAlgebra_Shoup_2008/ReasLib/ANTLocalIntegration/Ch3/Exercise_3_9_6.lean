/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.IntRAM

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch3.Exercise_3_9_6_PowCost
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch3.Definition_3_9_1_WellBehaved
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch3.Definition_3_7_1
public import Mathlib.Data.Nat.Size

/-!
# Exercise 3.9.6: computing `n ^ e` in time `O (M (len (n ^ e)))`

The source (printed as "Exercise 3.45") works under the §3.5 standing hypothesis that integer
multiplication of `ℓ`-length integers costs at most `M (ℓ)` with `M` a well-behaved complexity
function (`WellBehavedComplexity.WellBehaved`), and asks to show that for integers `n > 1` and
`e > 1` we can compute `n ^ e` in time `O (M (len (n ^ e)))`, where `len` is the source's length
(`Int.bitLength`).

The computation binary-powers `n` in `IntPowCost.roundsOf e = Nat.log2 e + 1` squaring rounds, one
per bit of `e`; its total charged work is the explicit sum
`IntPowCost.powStepCount M n e`, a total cost at the fixed output length `Nat.size (n ^ e)`.
Because the inputs are fixed, the `O` bound is the constant-factor bound
`powStepCount M n e ≤ C * M (len (n ^ e))` with `C ≥ 1`. The corresponding actual run, with digit
schedule `(e / 2 ^ k) % 2` and step count `powStepCount`, is the separate fact
`IntPowCost.powRun_exists` rather than an existential hidden inside the constant's meaning.
-/

public section

namespace Ch3.Exercise_3_9_6

/-- The §3.5 hypotheses bridge from the source's signed input `1 < n` to the natural-carrier input
`1 < n.toNat` used by the cost model. -/
theorem one_lt_toNat_of_one_lt {n : ℤ} (hn : 1 < n) : 1 < n.toNat :=
  sorry

/-- Exercise 3.9.6: under the §3.5 hypothesis that multiplication of `ℓ`-length integers costs
`M ℓ` with `M` well behaved, for integers `n > 1` and `e > 1` we can compute `n ^ e` in time
`O (M (len (n ^ e)))`. The total charged work of binary powering is
`IntPowCost.powStepCount M n.toNat e.toNat`, and there is a constant `C ≥ 1` with
`powStepCount M n.toNat e.toNat ≤ C * M (Nat.size (n.toNat ^ e.toNat))`, the multiplication cost at
the output length of `n.toNat ^ e.toNat` (the source's `n ^ e`, since `n > 1`). The constant is
absolute for the fixed inputs `n`, `e`, which is the `O`-constant content of the fixed-input
statement; for `M ℓ = ℓ` the round count `roundsOf e` works. -/
theorem computable (M : ℕ → ℝ) (hM : WellBehavedComplexity.WellBehaved M) (n e : ℤ)
    (hn : 1 < n) (he : 1 < e) :
    ∃ C : ℝ, 1 ≤ C ∧
      (IntPowCost.powStepCount M n.toNat e.toNat : ℝ) ≤
        C * M (Nat.size (n.toNat ^ e.toNat)) :=
  sorry

/-- Exercise 3.9.6 (1): the source's literal length form. For integers `n > 1` and `e > 1` the
binary-powering work `IntPowCost.powStepCount M n.toNat e.toNat` for the integer power
`n ^ e.toNat` (the source's `n ^ e`, with the `ℕ`-valued exponent) is at most `C ≥ 1` times
`M (len (n ^ e))`, where `len = Int.bitLength` is the source's length function. -/
theorem computable_at_outputLength (M : ℕ → ℝ)
    (hM : WellBehavedComplexity.WellBehaved M) (n e : ℤ) (hn : 1 < n) (he : 1 < e) :
    ∃ C : ℝ, 1 ≤ C ∧
      (IntPowCost.powStepCount M n.toNat e.toNat : ℝ) ≤ C * M (Int.bitLength (n ^ e.toNat)) :=
  sorry

/-- Exercise 3.9.6 (2): the natural-carrier form on `n e : ℕ`, for downstream reuse of the
binary-powering cost bound. -/
theorem computable_of_nat (M : ℕ → ℝ)
    (hM : WellBehavedComplexity.WellBehaved M) (n e : ℕ) (hn : 1 < n) (he : 1 < e) :
    ∃ C : ℝ, 1 ≤ C ∧
      (IntPowCost.powStepCount M n e : ℝ) ≤ C * M (Nat.size (n ^ e)) :=
  sorry

/-- Exercise 3.9.6 (3): a binary-powering run realizing the total cost. For `n > 1` and `e > 1`
there is a run `R : IntPowCost.PowRun M n e` computing `n ^ e` (so `R.value = n ^ e`) with
`R.stepCount = IntPowCost.powStepCount M n e`. -/
theorem powRun_computable (M : ℕ → ℝ)
    (hM : WellBehavedComplexity.WellBehaved M) (n e : ℕ) (hn : 1 < n) (he : 1 < e) :
    ∃ R : IntPowCost.PowRun M n e,
      R.value = n ^ e ∧ R.stepCount = IntPowCost.powStepCount M n e :=
  sorry


theorem powering_prefix_charge_uniform (M : ℕ → ℝ)
    (hM : WellBehavedComplexity.WellBehaved M) :
    ∃ K : ℝ, 0 < K ∧ ∀ n e : ℕ, 1 < n → 1 < e →
      (IntPowCost.powStepCount M n e : ℝ) ≤ K * M (Nat.size (n ^ e)) := by
  sorry

/-- The source's output-sensitive running time for an actual finite program. -/
theorem powering_at_output_length_RAM (M : ℕ → ℝ)
    (hM : ANTLocal.IntRAM.WellBehaved M) (hMul : ANTLocal.IntRAM.MultiplicationTimeBound M) :
    ∃ program : ANTLocal.IntRAM.Program, ∃ K : ℝ, ∃ C d : ℕ, 0 < K ∧ 0 < C ∧
      ∀ n e : ℕ, 1 < n → 1 < e →
        ANTLocal.IntRAM.ComputesWithin program [(n : ℤ), (e : ℤ)] [(n ^ e : ℕ)]
          (K * M (ANTLocal.IntRAM.bitLength (n ^ e : ℕ))) C d := by
  sorry

end Ch3.Exercise_3_9_6

end
