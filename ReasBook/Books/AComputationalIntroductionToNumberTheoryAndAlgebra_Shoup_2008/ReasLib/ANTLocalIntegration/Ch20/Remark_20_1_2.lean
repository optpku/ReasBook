/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch19.Remark_19_2_2
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.Algebra.Polynomial.IrreducibleCount
public import Mathlib.Probability.Distributions.Uniform

/-!
# Remark 20.1.2: a uniform monic polynomial of degree `ℓ` is irreducible with probability `≥ 1/(2ℓ)`

For a finite field `F` and `ℓ ≥ 1`, choosing a monic polynomial `f ∈ F[X]` of degree exactly `ℓ`
uniformly at random gives an irreducible `f` with probability at least `1 / (2ℓ)`. This is the
probabilistic reading of Theorem 19.2.8, motivating the generate-and-test Algorithm RIP for
constructing a monic irreducible polynomial of a prescribed degree.

The uniform choice is the uniform distribution on the canonical finite carrier
`Polynomial.MonicDegreeEq F ℓ` of monic polynomials of degree exactly `ℓ`; the favorable event is
`{g | Irreducible g.1}`. The counting content is
`Ch19.le_numberOfMonicIrreducibles_density_half` together with
`Polynomial.numberOfMonicIrreducibles_eq_fintype_card`.
-/

@[expose] public section

universe u

open Polynomial MeasureTheory ENNReal

namespace Ch20

/-- The standard monic polynomial `X ^ ℓ` of degree exactly `ℓ`, exhibited as an element of the
carrier `Polynomial.MonicDegreeEq F ℓ`; it witnesses that the carrier is nonempty. -/
noncomputable def monicDegreeEqMk (F : Type u) [Field F] (ℓ : ℕ) : MonicDegreeEq F ℓ :=
  MonicDegreeEq.mk (X ^ ℓ) (monic_X_pow ℓ) (natDegree_X_pow ℓ)

/-- Companion unfolding lemma for `monicDegreeEqMk`: the underlying polynomial is `X ^ ℓ`. -/
theorem monicDegreeEqMk_val (F : Type u) [Field F] (ℓ : ℕ) :
    (monicDegreeEqMk F ℓ).1 = X ^ ℓ :=
  rfl

/-- The uniform distribution on the canonical finite carrier `Polynomial.MonicDegreeEq F ℓ` of
monic polynomials over `F` of degree exactly `ℓ`, i.e. Mathlib's `PMF.uniformOfFintype` on that
carrier with nonemptiness supplied by `monicDegreeEqMk F ℓ`. -/
noncomputable def uniformMonicDegreeEq (F : Type u) [Field F] [Fintype F] (ℓ : ℕ) :
    PMF (MonicDegreeEq F ℓ) :=
  @PMF.uniformOfFintype (MonicDegreeEq F ℓ) _ ⟨monicDegreeEqMk F ℓ⟩

/-- Remark 20.1.2: for a finite field `F` and `ℓ ≥ 1`, a uniformly chosen monic polynomial of
degree exactly `ℓ` is irreducible with probability at least `1 / (2ℓ)`: the uniform distribution
on `Polynomial.MonicDegreeEq F ℓ` puts mass at least `1 / (2ℓ)` on the irreducible event
`{g | Irreducible g.1}`. -/
theorem remark_20_1_2_probability_ge (F : Type u) [Field F] [Fintype F] (ℓ : ℕ) (hℓ : 1 ≤ ℓ) :
    (1 : ℝ≥0∞) / (2 * (ℓ : ℝ≥0∞)) ≤
      (uniformMonicDegreeEq F ℓ).toOuterMeasure {g | Irreducible g.1} :=
  sorry

/-- Remark 20.1.2, cardinality-ratio form: for a finite field `F` and `ℓ ≥ 1`, the fraction of
monic degree-`ℓ` polynomials over `F` that are irreducible is at least `1 / (2ℓ)`. This is the
real-valued counterpart of the uniform-probability statement, obtained from
`Ch19.le_numberOfMonicIrreducibles_density_half` and
`Polynomial.numberOfMonicIrreducibles_eq_fintype_card`. -/
theorem remark_20_1_2_probability_ge_real (F : Type u) [Field F] [Fintype F]
    (ℓ : ℕ) (hℓ : 1 ≤ ℓ) :
    (1 : ℝ) / (2 * (ℓ : ℝ)) ≤
      (Fintype.card {g : MonicDegreeEq F ℓ // Irreducible g.1} : ℝ) /
        (Fintype.card (MonicDegreeEq F ℓ) : ℝ) :=
  sorry

end Ch20

end
