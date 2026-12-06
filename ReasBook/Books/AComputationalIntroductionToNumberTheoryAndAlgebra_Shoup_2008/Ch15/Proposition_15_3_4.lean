/-
Authors: Yankun Wang
-/

module

public import Mathlib.Analysis.Asymptotics.Lemmas
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch15.Proposition_15_3_3
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch15.Theorem_15_3_1

/-!
# Proposition 15.3.4: running time of Algorithm SEF at the final smoothness parameter

Shoup, §15.3 *An algorithm for factoring integers*. After Proposition 15.3.1 bounds the expected
running time `E[Z]` of Algorithm SEF by `(σ⁻¹ k² + k³) · len(n)^{O(1)}`, the source estimates
`k` and `σ⁻¹` and finally substitutes the smoothness parameter

> `y = exp[(1/√2)(log n · log log n)^{1/2}]`,

obtaining

> `E[Z] ≤ exp[(2√2 + o(1))(log n · log log n)^{1/2}]`.

Translation. The parameter `n` is a real parameter tending to infinity; the expected running time
`E[Z]` is carried as an explicit real-valued family `EZ`, and the `o(1)` is an explicit error
family `η` with `η =o[atTop] 1`. The displayed smoothness parameter and the exponential main term
are exposed as the concrete definitions `sefSubexponentialScale`, `sefSmoothnessParameter`, and
`sefRunningTimeBound`, and the
§15.3 input cost estimate at the prescribed parameter is the hypothesis `hEZ`, taken directly at the
SEDL scale `sefRunningTimeBoundMaxY` (the same interface consumed by
`prop_15_3_3_expectedRunTime_le`), not obtained through that proposition. The `o(1)` of the display
is produced by the theorem, not assumed.
-/

open Asymptotics Filter

public section

namespace Ch15

/-- The subexponential scale `d(n) = (log n · log log n)^{1/2}` appearing both in the prescribed
smoothness parameter and in the final running-time bound. -/
noncomputable def sefSubexponentialScale (n : ℝ) : ℝ :=
  Real.sqrt (Real.log n * Real.log (Real.log n))

/-- Defining equation of `sefSubexponentialScale`. -/
theorem sefSubexponentialScale_def (n : ℝ) :
    sefSubexponentialScale n = Real.sqrt (Real.log n * Real.log (Real.log n)) :=
  sorry

/-- The smoothness parameter chosen for Algorithm SEF in §15.3,
`y(n) = exp[(1/√2)(log n · log log n)^{1/2}]`. -/
noncomputable def sefSmoothnessParameter (n : ℝ) : ℝ :=
  Real.exp ((1 / Real.sqrt 2) * sefSubexponentialScale n)

/-- Defining equation of `sefSmoothnessParameter`. -/
theorem sefSmoothnessParameter_def (n : ℝ) :
    sefSmoothnessParameter n =
      Real.exp ((1 / Real.sqrt 2) * Real.sqrt (Real.log n * Real.log (Real.log n))) :=
  sorry

/-- The main term `exp[(2√2)(log n · log log n)^{1/2}]` of the source's running-time bound. -/
noncomputable def sefRunningTimeBound (n : ℝ) : ℝ :=
  Real.exp ((2 * Real.sqrt 2) * sefSubexponentialScale n)

/-- Defining equation of `sefRunningTimeBound`. -/
theorem sefRunningTimeBound_def (n : ℝ) :
    sefRunningTimeBound n =
      Real.exp ((2 * Real.sqrt 2) * Real.sqrt (Real.log n * Real.log (Real.log n))) :=
  sorry

/-- Proposition 15.3.4: with the smoothness parameter
`y = exp[(1/√2)(log n · log log n)^{1/2}]`, the expected running time `E[Z]` of Algorithm SEF
satisfies `E[Z] ≤ exp[(2√2 + o(1))(log n · log log n)^{1/2}]`.

`EZ` is the expected running time of Algorithm SEF, and `hEZ` is the SEDL-scale input cost
estimate that `(15.8)` starts from: `EZ n ≤ Real.exp ((1 + ε n) · sefRunningTimeBoundMaxY n
(sefSmoothnessParameter n))` with `ε =o[atTop] 1`. The conclusion produces the error family `η`
of the source's `o(1)`, together with its smallness `η =o[atTop] 1` and eventual domination of the
input error `ε`. The eventual assumptions `hlog1`, `hloglog0`, and `hylog0` make the double
logarithm, the ratio `Real.log n / Real.log y` and the prescribed substitution legitimate. -/
theorem expectedRunTime_le (EZ ε : ℝ → ℝ)
    (hEZ : ∀ᶠ n in atTop,
      EZ n ≤ Real.exp ((1 + ε n) * sefRunningTimeBoundMaxY n (sefSmoothnessParameter n)))
    (hε : ε =o[atTop] (fun (_ : ℝ) ↦ (1 : ℝ)))
    (hlog1 : ∀ᶠ n in atTop, 1 < Real.log n)
    (hloglog0 : ∀ᶠ n in atTop, 0 < Real.log (Real.log n))
    (hylog0 : ∀ᶠ n in atTop, 0 < Real.log (sefSmoothnessParameter n)) :
    ∃ η : ℝ → ℝ,
      η =o[atTop] (fun (_ : ℝ) ↦ (1 : ℝ)) ∧
        ∀ᶠ n in atTop,
          1 + ε n ≤ 1 + η n ∧
            EZ n ≤ sefRunningTimeBound n * Real.exp (η n * sefSubexponentialScale n) :=
  sorry

/-- Exponential display form of Proposition 15.3.4: the expected running time of Algorithm SEF is
eventually at most `exp[(2√2 + o(1))(log n · log log n)^{1/2}]`, with the `o(1)` produced as an
explicit family `η =o[atTop] 1` from the input cost estimate `hEZ` of `(15.8)`. -/
theorem expectedRunTime_le_exp (EZ ε : ℝ → ℝ)
    (hEZ : ∀ᶠ n in atTop,
      EZ n ≤ Real.exp ((1 + ε n) * sefRunningTimeBoundMaxY n (sefSmoothnessParameter n)))
    (hε : ε =o[atTop] (fun (_ : ℝ) ↦ (1 : ℝ)))
    (hlog1 : ∀ᶠ n in atTop, 1 < Real.log n)
    (hloglog0 : ∀ᶠ n in atTop, 0 < Real.log (Real.log n))
    (hylog0 : ∀ᶠ n in atTop, 0 < Real.log (sefSmoothnessParameter n)) :
    ∃ η : ℝ → ℝ,
      η =o[atTop] (fun (_ : ℝ) ↦ (1 : ℝ)) ∧
        ∀ᶠ n in atTop,
          1 + ε n ≤ 1 + η n ∧
            EZ n ≤
              Real.exp ((2 * Real.sqrt 2 + η n) * sefSubexponentialScale n) :=
  sorry

/-- The bound applies to the actual SEF program under the source choice of y. -/
alias sef_optimal_expected_execution := AntStatements.Ch15.sef_optimal_subexponential_actual_program

end Ch15

end

/-! Canonical special-function owners used above. -/
#check Real.exp
#check Real.sqrt
#check Real.log
