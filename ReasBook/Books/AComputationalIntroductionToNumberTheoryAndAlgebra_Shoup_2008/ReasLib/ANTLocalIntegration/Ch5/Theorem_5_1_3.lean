/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch5.Notation_5_1_1
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch5.Definition_5_1_4
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.NumberTheory.Chebyshev

/-!
# Theorem 5.1.3: `ϑ(x) = Θ(π(x) log x)`

Source (Shoup, §5.1, Theorem 5.5, labelled `Theorem 5.1.3` here): Chebyshev's theta function
`ϑ(x) = ∑_{p ≤ x} log p` and the prime-counting function `π(x)` satisfy
`ϑ(x) = Θ(π(x) log x)` as `x → ∞`.

Both objects are already canonical: `ϑ` is mathlib's `Chebyshev.theta` (the owner of
`∑_{p ≤ x} log p`, recorded in `Ch5.Definition_5_1_4`) and `π` is the chapter's real-indexed
prime count `Nat.primeCountingReal` (owned by `Ch5.Notation_5_1_1`). The book's two-sided `Θ` is
`Asymptotics.IsTheta` along `atTop`. The main theorem states the source claim verbatim; the
two one-sided `Asymptotics.IsBigO` companions expose its content for downstream use. Mathlib's
sharper estimate `π(x) − ϑ(x)/log x = O(x / log² x)` is only recalled by `#check`, not restated,
since it is strictly stronger than the source claim.
-/

@[expose] public section

open Filter Real Topology

open scoped Asymptotics

namespace Nat

/-- Theorem 5.1.3: `ϑ(x) = Θ(π(x) log x)`. With `ϑ` the mathlib theta function
`Chebyshev.theta x = ∑_{p ≤ x} log p` and `π` the chapter prime count `primeCountingReal`, this
reads `Chebyshev.theta =Θ[atTop] (fun x : ℝ ↦ (primeCountingReal x : ℝ) * Real.log x)`. -/
theorem primeCountingReal_isTheta_mul_log :
    Asymptotics.IsTheta atTop Chebyshev.theta
      (fun x : ℝ ↦ (primeCountingReal x : ℝ) * Real.log x) :=
  by
    constructor
    · rw [Asymptotics.isBigO_iff]
      refine ⟨1, Filter.Eventually.of_forall fun x => ?_⟩
      simp only [one_mul, Real.norm_eq_abs, abs_of_nonneg (Chebyshev.theta_nonneg x)]
      exact (Chebyshev.theta_le_pi_mul_log' x).trans (le_abs_self _)
    · let c : ℝ := Real.log 2 / 4
      have hc : 0 < c := by
        dsimp [c]
        exact _root_.div_pos (Real.log_pos (show (1 : ℝ) < 2 by norm_num)) (by norm_num)
      obtain ⟨C, hC⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
      let D := max C 0 + 4
      have hD : 0 ≤ D := by
        dsimp [D]
        linarith [le_max_right C 0]
      rw [Asymptotics.isBigO_iff]
      refine ⟨(Real.log 4 + 1) / c, ?_⟩
      filter_upwards [Filter.eventually_ge_atTop (2 : ℝ),
        Filter.eventually_ge_atTop ((D / c)^2),
        Chebyshev.eventually_primeCounting_le (ε := 1) (by norm_num)] with x hx hxD hpi
      have hx0 : 0 ≤ x := by linarith
      have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
      have hlogx : 0 < Real.log x := Real.log_pos (by linarith)
      have hsx := Real.sq_sqrt hx0
      have hdsqrt : D / c ≤ Real.sqrt x := Real.le_sqrt_of_sq_le hxD
      have hDle : D ≤ Real.sqrt x * c := (div_le_iff₀ hc).mp hdsqrt
      have hDerr : D * Real.sqrt x ≤ c * x := by
        have h := mul_le_mul_of_nonneg_right hDle (Real.sqrt_nonneg x)
        calc
          D * Real.sqrt x ≤ Real.sqrt x * c * Real.sqrt x := h
          _ = c * (Real.sqrt x)^2 := by ring
          _ = c * x := by rw [hsx]
      have hlogp : Real.log (x + 2) ≤ 4 * Real.sqrt x := by
        have h := Real.log_le_rpow_div (x := x + 2) (by positivity : 0 ≤ x + 2)
          (by norm_num : 0 < (1 / 2 : ℝ))
        rw [← Real.sqrt_eq_rpow] at h
        have hs : Real.sqrt (x + 2) ≤ 2 * Real.sqrt x :=
          (Real.sqrt_le_left (by positivity)).2 (by nlinarith [hsx])
        linarith
      have hsumerr : C * Real.sqrt x + Real.log (x + 2) ≤ c * x := by
        have hmax := mul_le_mul_of_nonneg_right (le_max_left C 0) (Real.sqrt_nonneg x)
        have h := hDerr
        dsimp [D] at h
        nlinarith [h, hmax, hlogp]
      have hθ : c * x ≤ Chebyshev.theta x := by
        have hψ := Chebyshev.psi_ge' hx0
        have hΔ := hC x
        have hmul := mul_le_mul_of_nonneg_right (show 0 ≤ x - 2 by linarith) hlog2
        dsimp [c] at hsumerr ⊢
        linarith
      have hpi' : (primeCountingReal x : ℝ) * Real.log x ≤ (Real.log 4 + 1) * x :=
        (le_div_iff₀ hlogx).mp hpi
      have hk : 0 ≤ (Real.log 4 + 1) / c := by
        have : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
        positivity
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity),
        abs_of_nonneg (Chebyshev.theta_nonneg x)]
      calc
        _ ≤ (Real.log 4 + 1) * x := hpi'
        _ = ((Real.log 4 + 1) / c) * (c * x) := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left hθ hk

/-- First halfway bound toward `Theorem 5.1.3`: `ϑ(x) = O(π(x) log x)`, the direction obtained
from the termwise bound `log p ≤ log x` for every prime `p ≤ x`. -/
theorem primeCountingReal_theta_isBigO_mul_log :
    Asymptotics.IsBigO atTop Chebyshev.theta
      (fun x : ℝ ↦ (primeCountingReal x : ℝ) * Real.log x) :=
  by exact primeCountingReal_isTheta_mul_log.1

/-- Second halfway bound toward `Theorem 5.1.3`: `π(x) log x = O(ϑ(x))`, the direction obtained by
restricting the sum to the primes in `(x^{1/2}, x]`. -/
theorem primeCountingReal_mul_log_isBigO_theta :
    Asymptotics.IsBigO atTop (fun x : ℝ ↦ (primeCountingReal x : ℝ) * Real.log x)
      Chebyshev.theta :=
  by exact primeCountingReal_isTheta_mul_log.2

end Nat

end

/-
Theorem 5.1.3: bridges to the source's defining readings and to the sharper mathlib estimate.
`Chebyshev.theta_eq_sum_primesLE` identifies `ϑ` with the source sum `∑_{p ≤ x} log p`, and
`Nat.primeCountingReal_def` identifies `π` with the prime count at the floor. The final check
recalls mathlib's strictly stronger error estimate rather than restating it.
-/
#check Chebyshev.theta_eq_sum_primesLE
#check Nat.primeCountingReal_def
#check Chebyshev.primeCounting_sub_theta_div_log_isBigO
