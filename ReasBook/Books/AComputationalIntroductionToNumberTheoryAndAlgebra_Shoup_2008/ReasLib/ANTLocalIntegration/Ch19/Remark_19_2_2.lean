/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch19.Definition_19_2_2
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch19.Theorem_19_2_8
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.Algebra.Polynomial.IrreducibleCount
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Remark 19.2.2: sharpness and density of the bounds for `Π_F(ℓ)`

With `q = Fintype.card F` and `Π_F(ℓ) = Polynomial.numberOfMonicIrreducibles F ℓ`, the
bounds of (19.2) are tight; the lower bound keeps `Π_F(ℓ)` positive and bounds the
fraction of monic degree-`ℓ` polynomials that are irreducible below by `1 / (2ℓ)`; and
(19.3) says that this fraction approaches `1 / ℓ` as either `q` or `ℓ` becomes large.

Sharpness is recorded in the form of the source: `Π_F(2) = q ^ 2 / (2 * 2)` at `q = 2`
(equivalently `Π_F(2) = 1`, the single monic degree-2 irreducible `X ^ 2 + X + 1` over
`𝔽₂`), and `Π_F(1) = q` for every finite field `F`. The two variation modes of (19.3) are
stated separately: one fixes `F` and lets `ℓ → ∞`, the other fixes `ℓ ≥ 1` and lets
`q → ∞` along the concrete finite fields `GaloisField p i` of cardinality `p ^ i`.
-/

@[expose] public section

universe u

open Polynomial Filter Asymptotics

namespace Ch19

/-- Remark 19.2.2 (1): the lower bound `q ^ ℓ ≤ 2 * ℓ * Π_F(ℓ)` of (19.2) is tight, with
`Π_F(2) = q ^ 2 / (2 * 2)` at `q = 2`, i.e. the single monic irreducible degree-2
polynomial over a field `F` with `Fintype.card F = 2` is `X ^ 2 + X + 1`. -/
theorem numberOfMonicIrreducibles_two_two (F : Type u) [Field F] [Fintype F]
    (h : Fintype.card F = 2) :
    Polynomial.numberOfMonicIrreducibles F 2 = 1 :=
  sorry

/-- Remark 19.2.2 (2): the upper bound `ℓ * Π_F(ℓ) ≤ q ^ ℓ` of (19.2) is tight at
`ℓ = 1`, i.e. `Π_F(1) = q` for every finite field `F`. -/
theorem numberOfMonicIrreducibles_one (F : Type u) [Field F] [Fintype F] :
    Polynomial.numberOfMonicIrreducibles F 1 = Fintype.card F :=
  sorry

/-- Remark 19.2.2 (3): the first inequality of (19.2) implies `Π_F(ℓ) > 0` for every
field `F` and every `ℓ ≥ 1`. -/
theorem numberOfMonicIrreducibles_pos (F : Type u) [Field F] [Finite F] (ℓ : ℕ) (hℓ : 1 ≤ ℓ) :
    0 < Polynomial.numberOfMonicIrreducibles F ℓ :=
  sorry

/-- Remark 19.2.2 (4): the fraction of all monic degree-`ℓ` polynomials that are
irreducible is at least `1 / (2ℓ)`, i.e. `1 / (2 * ℓ) ≤ Π_F(ℓ) / q ^ ℓ` with
`q = Fintype.card F`, for every finite field `F` and every `ℓ ≥ 1`. -/
theorem numberOfMonicIrreducibles_density_ge (F : Type u) [Field F] [Fintype F] (ℓ : ℕ)
    (hℓ : 1 ≤ ℓ) :
    (1 : ℝ) / (2 * (ℓ : ℝ)) ≤
      (Polynomial.numberOfMonicIrreducibles F ℓ : ℝ) / (Fintype.card F : ℝ) ^ ℓ :=
  sorry

/-- Remark 19.2.2 (4), bridge to the literal source denominator: the same lower bound
`1 / (2 * ℓ) ≤ Π_F(ℓ) / q ^ ℓ` holds with `q ^ ℓ` replaced by the number
`Fintype.card (MonicDegreeEq F ℓ)` of monic degree-`ℓ` polynomials, which equals `q ^ ℓ`
by `Polynomial.cardMonicDegreeEq`. -/
theorem numberOfMonicIrreducibles_density_ge_card (F : Type u) [Field F] [Fintype F] (ℓ : ℕ)
    (hℓ : 1 ≤ ℓ) :
    (1 : ℝ) / (2 * (ℓ : ℝ)) ≤
      (Polynomial.numberOfMonicIrreducibles F ℓ : ℝ) /
        (Fintype.card (MonicDegreeEq F ℓ) : ℝ) :=
  sorry

/-- Remark 19.2.2 (5), `ℓ`-variation half of (19.3): for a fixed finite field `F`, the
deviation of the density `Π_F(ℓ) / q ^ ℓ` of monic irreducible polynomials from `1 / ℓ`
tends to `0` as `ℓ → ∞`. -/
theorem numberOfMonicIrreducibles_density_tendsto_in_degree (F : Type u) [Field F]
    [Fintype F] :
    Tendsto (fun ℓ : ℕ ↦
        (Polynomial.numberOfMonicIrreducibles F ℓ : ℝ) / (Fintype.card F : ℝ) ^ ℓ -
          (1 : ℝ) / (ℓ : ℝ))
      atTop (nhds 0) :=
  sorry

/-- Remark 19.2.2 (6), `q`-variation half of (19.3): for each fixed `ℓ ≥ 1`, along the
finite fields `GaloisField p i` of cardinality `q = p ^ i`, the fraction
`Π_{F q}(ℓ) / q ^ ℓ` of monic degree-`ℓ` polynomials that are irreducible tends to
`1 / ℓ` as `q → ∞`. -/
theorem numberOfMonicIrreducibles_density_tendsto_in_card (p : ℕ) [Fact p.Prime] (ℓ : ℕ)
    (hℓ : 1 ≤ ℓ) :
    Tendsto (fun i : ℕ ↦
        (Polynomial.numberOfMonicIrreducibles (GaloisField p i) ℓ : ℝ) /
          ((p : ℝ) ^ i) ^ ℓ)
      atTop (nhds ((1 : ℝ) / (ℓ : ℝ))) :=
  sorry


/-- The density approximation is uniform over finite fields of arbitrary
cardinality, in addition to the two one-parameter limit statements. -/
theorem numberOfMonicIrreducibles_uniform_density_error
    (F : Type u) [Field F] [Fintype F] (ℓ : ℕ) (hℓ : 1 ≤ ℓ) :
    |(Polynomial.numberOfMonicIrreducibles F ℓ : ℝ) / (Fintype.card F : ℝ) ^ ℓ -
      1 / (ℓ : ℝ)| ≤
      2 / ((ℓ : ℝ) * (Fintype.card F : ℝ) ^ (ℓ - ℓ / 2)) := sorry

end Ch19

end
