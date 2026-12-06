/-
Authors: Yankun Wang
-/

module
public import Mathlib.Probability.Distributions.Uniform

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch9.Definition_9_1_1_RandomBit

/-!
# Random-bit and random-bit-string assignment notation (§9.1, Notation 9.1.1)

The source writes `y ← {0, 1}` for the assignment of a uniformly random bit to a variable `y`,
as an abbreviation of the Definition 9.1.1 random-bit instruction `y ← RAND`, and
`y ← {0, 1}^{×ℓ}` for the assignment of a uniformly random bit string of length `ℓ`.

The reusable owners already exist: the fair-bit law `uniformBitLaw` and the bundled instruction
`RandomBitInstruction` with its realized bit `bitAt` (Definition 9.1.1, module
`Ch9.Definition_9_1_1_RandomBit`), and the length-indexed bit-string carrier `ExecutionPath ℓ`
(module `Ch9.Definition_9_2_2_ExecutionPath`). This file only adds the source-facing surface: the
single-bit assignment `RandomBitmap` with its uniformity law, and the bit-string carrier
`RandomBitString` with the snoc-style accumulation `RandomBitmap.extend`. Independence of the
draws is inherited from `RandomBitInstruction.independent` and is not restated here.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace ProbabilisticAlgorithm

universe u

/-- Notation 9.1.1: the value assigned to a variable `y` by the high-level assignment
`y ← {0, 1}`, i.e. the random bit drawn by the underlying Definition 9.1.1 random-bit
instruction at sample point `ω`. -/
def RandomBitmap {Ω : Type u} [MeasurableSpace Ω] (R : RandomBitInstruction Ω) (ω : Ω) : Bool :=
  R.bitAt ω

/-- Notation 9.1.1: the value assigned by `y ← {0, 1}` is the realized bit `R.bitAt` of the
underlying random-bit instruction. -/
theorem RandomBitmap.eq_bitAt {Ω : Type u} [MeasurableSpace Ω] (R : RandomBitInstruction Ω)
    (ω : Ω) : RandomBitmap R ω = R.bitAt ω := sorry

/-- Notation 9.1.1: the value assigned by `y ← {0, 1}` is uniformly distributed on `{0, 1}`,
with the fair-bit law `uniformBitLaw` of Definition 9.1.1. -/
theorem RandomBitmap.hasLaw {Ω : Type u} [MeasurableSpace Ω] (R : RandomBitInstruction Ω) :
    HasLaw (RandomBitmap R) uniformBitLaw R.P := sorry

/-- Notation 9.1.1: the carrier of the values assigned by `y ← {0, 1}^{×ℓ}`, a bit string of
length `ℓ`, realized as an execution path `Fin ℓ → Bool`. -/
abbrev RandomBitString (ℓ : ℕ) : Type := ExecutionPath ℓ

/-- Notation 9.1.1: appending the bit assigned by `y ← {0, 1}` to a bit string of length `ℓ`,
producing the bit string of length `ℓ + 1` assigned by `y ← {0, 1}^{×(ℓ+1)}`. -/
def RandomBitmap.extend {Ω : Type u} [MeasurableSpace Ω] (R : RandomBitInstruction Ω) (ω : Ω)
    (w : RandomBitString R.ℓ) : RandomBitString (R.ℓ + 1) :=
  R.extend ω w

/-- The first `ℓ` bits of a bit string extended by a random bit are the original bits. -/
theorem RandomBitmap.extend_castSucc {Ω : Type u} [MeasurableSpace Ω]
    (R : RandomBitInstruction Ω) (ω : Ω) (w : RandomBitString R.ℓ) (i : Fin R.ℓ) :
    RandomBitmap.extend R ω w (Fin.castSucc i) = w i := sorry

/-- The last bit of a bit string extended by a random bit is the bit assigned by
`y ← {0, 1}`. -/
theorem RandomBitmap.extend_last {Ω : Type u} [MeasurableSpace Ω] (R : RandomBitInstruction Ω)
    (ω : Ω) (w : RandomBitString R.ℓ) :
    RandomBitmap.extend R ω w (Fin.last R.ℓ) = RandomBitmap R ω := sorry

end ProbabilisticAlgorithm

end

@[expose] public section
open ProbabilityTheory
open scoped ENNReal

namespace ProbabilisticAlgorithm

/-- One bit and a length-ell bit string use the uniform laws on their carriers. -/
noncomputable def uniformRandomBit : PMF Bool :=
  PMF.uniformOfFintype Bool

noncomputable def uniformRandomBitString (ell : ℕ) : PMF (RandomBitString ell) :=
  PMF.uniformOfFintype (RandomBitString ell)

theorem uniformRandomBit_apply (b : Bool) :
    uniformRandomBit b = (2 : ℝ≥0∞)⁻¹ := by sorry

theorem uniformRandomBitString_apply (ell : ℕ) (w : RandomBitString ell) :
    uniformRandomBitString ell w = ((2 : ℝ≥0∞)^ell)⁻¹ := by sorry

end ProbabilisticAlgorithm
