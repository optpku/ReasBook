/-
Authors: Yankun Wang
-/

module

public import Mathlib.Probability.ProbabilityMassFunction.Integrals
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Definition_8_12_1
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Remark_8_12_2

/-!
# Remark 8.12.1: §8.4 results in the countably infinite case

In the countably infinite discrete setting of §8.10.4 the sample space `Ω` carries a probability
distribution `p : PMF Ω` and a real-valued random variable is a plain function `X : Ω → ℝ` with
expectation the Bochner integral `E[X] = ∫ ω, X ω ∂p.toMeasure`. The source remark says that all
results of §8.4 carry over "essentially unchanged", while convergence issues must be watched: the
regrouping identities (8.19) and (8.20) hold provided the relevant expectation *exists*, linearity
(Theorem 8.14) and the finite-sum identity (8.21) hold under *finite* individual expectations, and
additivity/scaling may fail only in the `±∞` exceptional cases (the broader additivity clause, under
existence of `E[X]`, `E[Y]` and `E[X + Y]`, is stated explicitly), and the §8.4 strict monotonicity
`X < Y ⟹ E[X] < E[Y]` carries over under finite expectations. Here "`E[X]` exists" is the
integrability hypothesis `Integrable X p.toMeasure`, while "`E[X]` finite" is the project predicate
`PMF.HasFiniteExpectation p X`; the two are bridged by
`PMF.hasFiniteExpectation_iff_integrable`. The general integration owners are recorded in the
trailing `#check` block, and infinite-sum interchange is deliberately not asserted (see Remark
8.12.3 and Theorem 8.40).
-/

universe u v

open MeasureTheory ProbabilityTheory
open scoped BigOperators

public section

namespace ProbabilityTheory

namespace PMF

variable {Ω : Type u} [MeasurableSpace Ω] [MeasurableSingletonClass Ω]

/- Remark 8.12.1 (1) and (2): equations (8.19) and (8.20) hold provided `E[X]`, respectively
`E[f(X)]`, exists. Here "exists" is the integrability hypothesis `Integrable ... p.toMeasure`, which
is the hypothesis of the already formalized Remark 8.12.2 identities, so these clauses are canonical
reuse rather than re-declared owners. The source distinguishes this "exists" hypothesis from the
finite-expectation hypothesis `PMF.HasFiniteExpectation`; neither identity below assumes finiteness.

`#check` is monomorphized to `PMF Ω` and real-valued `f` (matching the corresponding declarations in
`Ch8/Remark_8_12_2.lean`). -/
#check fun {Ω : Type u} [MeasurableSpace Ω] [MeasurableSingletonClass Ω] (p : PMF Ω) (X : Ω → ℝ)
  (hX : Integrable X p.toMeasure) ↦
  (expectation_eq_tsum_image p X hX : ∫ ω, X ω ∂p.toMeasure = ∑' s, s * ((p.map X) s).toReal)
#check fun {Ω : Type u} [MeasurableSpace Ω] [MeasurableSingletonClass Ω] (p : PMF Ω) (X : Ω → ℝ)
  (f : ℝ → ℝ) (hf : Integrable (fun ω ↦ f (X ω)) p.toMeasure) ↦
  (expectation_comp_eq_tsum_image p X f hf :
    ∫ ω, f (X ω) ∂p.toMeasure = ∑' s, f s * ((p.map X) s).toReal)

/-- Remark 8.12.1 (3). Theorem 8.14 (additivity) in the countably infinite case: if `X` and `Y` are
real-valued random variables on `p : PMF Ω` with *finite* expectations (`HasFiniteExpectation p X`,
`HasFiniteExpectation p Y`), the additional hypothesis the source requires in the countably infinite
setting, then `E[X + Y] = E[X] + E[Y]`, i.e.
`∫ ω, X ω + Y ω ∂p.toMeasure = ∫ ω, X ω ∂p.toMeasure + ∫ ω, Y ω ∂p.toMeasure`. -/
theorem integral_add_of_hasFiniteExpectation (p : PMF Ω) (X Y : Ω → ℝ)
    (hX : HasFiniteExpectation p X) (hY : HasFiniteExpectation p Y) :
    ∫ ω, X ω + Y ω ∂p.toMeasure = ∫ ω, X ω ∂p.toMeasure + ∫ ω, Y ω ∂p.toMeasure := sorry

/-- Remark 8.12.1 (4). The source's broader additivity clause: if `E[X]` and `E[Y]` exist (here
`Integrable X p.toMeasure` and `Integrable Y p.toMeasure`) and `E[X + Y]` also exists (here
`Integrable (fun ω ↦ X ω + Y ω) p.toMeasure`), then `E[X + Y] = E[X] + E[Y]`.

The integrability of `X + Y` is precisely the Lean-visible exclusion of the two exceptional cases
`E[X] = ∞, E[Y] = -∞` and `E[X] = -∞, E[Y] = ∞`: in the source's positive/negative-part
convention `E[X]` is `+∞` exactly when `X⁺` has infinite expectation and `X⁻` has finite one, so
`E[X] = ∞` and `E[Y] = -∞` makes the negative part `(X + Y)⁻ = X⁻ + Y⁺` have infinite
expectation while the positive part `(X + Y)⁺ = X⁺ + Y⁻` stays finite, in which case `E[X + Y]`
does not exist; symmetrically for `E[X] = -∞, E[Y] = ∞`. If neither case occurs, `E[X + Y]`
exists, and the identity holds. The hypothesis is deliberately weaker than finiteness of `X` and
`Y`; the finite case is the previous declaration. -/
theorem integral_add_of_integrable_of_not_opposite (p : PMF Ω) (X Y : Ω → ℝ)
    (hX : Integrable X p.toMeasure) (hY : Integrable Y p.toMeasure)
    (hXY : Integrable (fun ω ↦ X ω + Y ω) p.toMeasure) :
    ∫ ω, X ω + Y ω ∂p.toMeasure = ∫ ω, X ω ∂p.toMeasure + ∫ ω, Y ω ∂p.toMeasure := sorry

/-- Remark 8.12.1 (5). Theorem 8.14 (scaling) in the countably infinite case: if `E[X]` exists, so
in particular when `X` has finite expectation (`HasFiniteExpectation p X`), and `a ≠ 0`, then
`E[aX] = a E[X]`, i.e. `∫ ω, a * X ω ∂p.toMeasure = a * ∫ ω, X ω ∂p.toMeasure`. The source's only
exception is `a = 0` with `E[X] = ±∞`; `a ≠ 0` rules it out. -/
theorem integral_const_mul_of_ne_zero (p : PMF Ω) (X : Ω → ℝ) (a : ℝ) (ha : a ≠ 0)
    (hX : HasFiniteExpectation p X) :
    ∫ ω, a * X ω ∂p.toMeasure = a * ∫ ω, X ω ∂p.toMeasure := sorry

variable {ι : Type v}

/-- Remark 8.12.1 (6). Equation (8.21) in the countably infinite case. For a finite family
`{Xᵢ}_{i ∈ s}` of real-valued random variables on `p : PMF Ω`, if each individual expectation
`E[Xᵢ]` is finite (`HasFiniteExpectation p (X i)` for every `i ∈ s`), then
`E[∑_{i ∈ s} Xᵢ] = ∑_{i ∈ s} E[Xᵢ]`, i.e.
`∫ ω, ∑ i ∈ s, X i ω ∂p.toMeasure = ∑ i ∈ s, ∫ ω, X i ω ∂p.toMeasure`. -/
theorem integral_finsetSum_of_hasFiniteExpectation (p : PMF Ω) (s : Finset ι)
    (X : ι → Ω → ℝ) (hX : ∀ i ∈ s, HasFiniteExpectation p (X i)) :
    ∫ ω, ∑ i ∈ s, X i ω ∂p.toMeasure = ∑ i ∈ s, ∫ ω, X i ω ∂p.toMeasure := sorry

/-- Remark 8.12.1 (7). The strict monotonicity observation of §8.4 in the countably infinite case:
if `X < Y` pointwise and both `X` and `Y` have finite expectations (`HasFiniteExpectation p X`,
`HasFiniteExpectation p Y`), then `E[X] < E[Y]`, i.e.
`∫ ω, X ω ∂p.toMeasure < ∫ ω, Y ω ∂p.toMeasure`. -/
theorem integral_lt_integral_of_lt (p : PMF Ω) (X Y : Ω → ℝ) (hXY : ∀ᵐ ω ∂p.toMeasure, X ω < Y ω) (hX : HasFiniteExpectation p X) (hY : HasFiniteExpectation p Y) :
    ∫ ω, X ω ∂p.toMeasure < ∫ ω, Y ω ∂p.toMeasure := sorry

end PMF

end ProbabilityTheory

-- Remark 8.12.1 canonical reuse: mathlib already owns each §8.4 identity at the Bochner-integral
-- level, so only the discrete side conditions and the source-specific infinite-expectation
-- caveats are restated above; the non-strict order form is mathlib `integral_mono`. Infinite-sum
-- interchange `E[∑_i X_i] = ∑_i E[X_i]` is deliberately *not* asserted; it fails in general (Remark 8.12.3 and
-- Example 8.49) and needs non-negativity of the summands (Theorem 8.40).
#check @MeasureTheory.integral_add
#check @MeasureTheory.integral_const_mul
#check @MeasureTheory.integral_finsetSum
#check @MeasureTheory.integral_mono
#check @MeasureTheory.integral_map
#check @PMF.integral_eq_tsum
#check @PMF.HasFiniteExpectation
#check @PMF.hasFiniteExpectation_iff_integrable
#check fun {Ω : Type u} [MeasurableSpace Ω] [MeasurableSingletonClass Ω] (p : PMF Ω) (X Y : Ω → ℝ)
  (hX : p.HasFiniteExpectation X) (hY : p.HasFiniteExpectation Y) ↦
  (p.integral_add_of_hasFiniteExpectation X Y hX hY :
    ∫ ω, X ω + Y ω ∂p.toMeasure = ∫ ω, X ω ∂p.toMeasure + ∫ ω, Y ω ∂p.toMeasure)
