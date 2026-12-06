/-
Authors: Yankun Wang
-/

module

public import Mathlib.Probability.Distributions.Uniform
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch9.Definition_9_2_2_ExecutionPath

/-!
# Random-bit instructions (§9.1)

Definition 9.1.1 of the source describes the instruction `γ ← RAND` of an arithmetic-random
machine: executing it assigns to `γ` a bit sampled uniformly from `{0, 1}`, independently of the
execution of every other random-bit instruction. The source does not introduce a separate
instruction grammar (that is deferred to the RAM description of §3.2), so this module records
the instruction as

* the canonical fair-bit law `uniformBitLaw` on `Bool` (the measure of `{0, 1}`);
* the property `IsRandomBitInstruction` of a selected step in a step-indexed bit family: every
  instruction draw `bit · i` is fair under `P`, the family is jointly independent, and the
  executed bit `bit ω (step ω)` is independent of the draws at all other instructions;
* the bundled view `RandomBitInstruction` carrying the sample space, probability measure, the
  index of the current step, and the per-step bits, together with its derived realized bit
  `bitAt` and the bridge `extend` into the execution paths of Definition 9.2.2.

The bits and the selected step are concrete data; only the law/independence obligations are
deferred.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

@[expose] public section

universe u

namespace ProbabilisticAlgorithm

/-- The uniform distribution on the two bits `{0, 1}`: the law of the value assigned by a
`γ ← RAND` instruction. -/
noncomputable def uniformBitLaw : Measure Bool :=
  (PMF.uniformOfFinset ({false, true} : Finset Bool) (by decide)).toMeasure

/-- The fair-bit law is a probability measure. -/
theorem uniformBitLaw_univ : uniformBitLaw Set.univ = 1 := sorry

/-- A `0` bit has probability `1/2` under the fair-bit law. -/
theorem uniformBitLaw_apply_false : uniformBitLaw {false} = (2 : ℝ≥0∞)⁻¹ := sorry

/-- A `1` bit has probability `1/2` under the fair-bit law. -/
theorem uniformBitLaw_apply_true : uniformBitLaw {true} = (2 : ℝ≥0∞)⁻¹ := sorry

/-- The bit drawn by the random-bit instruction executed at sample point `ω`: the bit `bit ω i`
at the executed index `i = step ω`. This is the value assigned to `γ`. -/
def BitFamily.bitAt {Ω : Type u} {ℓ : ℕ} (bit : Ω → Fin ℓ → Bool) (step : Ω → Fin ℓ)
    (ω : Ω) : Bool :=
  bit ω (step ω)

/-- The source's `γ ← RAND` instruction, embedded in a run with `ℓ` random-bit instructions:
`step ω` is the index of the instruction executed at `ω`, and executing it assigns to `γ` the
bit `BitFamily.bitAt bit step ω = bit ω (step ω)`. Every instruction draw `bit · i` is
measurable and has the uniform law on `{0, 1}`, and the draws are jointly independent. The
value assigned to `γ`, the executed bit `bit · (step ·)`, is itself a random variable with the
uniform law `uniformBitLaw`. -/
def IsRandomBitInstruction {Ω : Type u} [MeasurableSpace Ω] {ℓ : ℕ} (P : Measure Ω)
    (_ : IsProbabilityMeasure P) (step : Ω → Fin ℓ)
    (bit : Ω → Fin ℓ → Bool) : Prop :=
  IsProbabilityMeasure P ∧ (∀ ω, Measurable (fun i ↦ bit ω i)) ∧
    (∀ i, HasLaw (fun ω ↦ bit ω i) uniformBitLaw P) ∧
      iIndepFun (fun i ω ↦ bit ω i) P ∧
        Measurable (fun ω ↦ bit ω (step ω)) ∧
          HasLaw (fun ω ↦ bit ω (step ω)) uniformBitLaw P

/-- Characterization of `IsRandomBitInstruction`: `P` is a probability measure, every
instruction draw is measurable and has the uniform law `uniformBitLaw`, the draws are jointly
independent, and the executed bit `bit ω (step ω)` is measurable and has the uniform law
`uniformBitLaw`. -/
theorem isRandomBitInstruction_iff {Ω : Type u} [MeasurableSpace Ω] {ℓ : ℕ} (P : Measure Ω)
    (isProbabilityMeasure : IsProbabilityMeasure P) (step : Ω → Fin ℓ)
    (bit : Ω → Fin ℓ → Bool) :
    IsRandomBitInstruction P isProbabilityMeasure step bit ↔
      IsProbabilityMeasure P ∧ (∀ ω, Measurable (fun i ↦ bit ω i)) ∧
        (∀ i, HasLaw (fun ω ↦ bit ω i) uniformBitLaw P) ∧
          iIndepFun (fun i ω ↦ bit ω i) P ∧
            Measurable (fun ω ↦ bit ω (step ω)) ∧
              HasLaw (fun ω ↦ bit ω (step ω)) uniformBitLaw P :=
  sorry

/-- A run of a probabilistic algorithm viewed through its random-bit instructions: the number
`ℓ` of random-bit instructions, the probability measure `P` on the sample space, the index
`step ω` of the executed random-bit instruction, and the bit `bit ω i` at instruction slot `i`.
The fields record the uniform law of every instruction draw, joint independence of the
random-bit instruction draws, and that the value assigned to `γ`, `bitAt`, is a measurable
random variable with the uniform law `uniformBitLaw`. -/
structure RandomBitInstruction (Ω : Type u) [MeasurableSpace Ω] where
  /-- The number of random-bit instructions in the run. -/
  ℓ : ℕ
  /-- The probability measure of the random experiment. -/
  P : Measure Ω
  /-- `P` is a probability measure. -/
  isProbabilityMeasure : IsProbabilityMeasure P
  /-- The index of the currently executed random-bit instruction. -/
  step : Ω → Fin ℓ
  /-- `bit ω i` is the bit at the `i`-th random-bit instruction slot at sample point `ω`. -/
  bit : Ω → Fin ℓ → Bool
  /-- Every step-indexed bit is measurable. -/
  bit_measurable : ∀ ω, Measurable (fun i ↦ bit ω i)
  /-- Every instruction draw is uniform on `{0, 1}`. -/
  isUniform : ∀ i, HasLaw (fun ω ↦ bit ω i) uniformBitLaw P
  /-- The random-bit instruction draws are jointly independent. -/
  independent : iIndepFun (fun i ω ↦ bit ω i) P
  /-- The value assigned to `γ`, the executed bit `bit · (step ·)`, is measurable. -/
  bitAt_measurable : Measurable (fun ω ↦ bit ω (step ω))
  /-- The value assigned to `γ` is sampled uniformly from `{0, 1}`. -/
  bitAt_isUniform : HasLaw (fun ω ↦ bit ω (step ω)) uniformBitLaw P

namespace RandomBitInstruction

variable {Ω : Type u} [MeasurableSpace Ω]

/-- Construct the bundled random-bit instruction from its explicit data and the property that
it satisfies Definition 9.1.1. -/
def ofStep (ℓ : ℕ) (P : Measure Ω) (isProbabilityMeasure : IsProbabilityMeasure P)
    (step : Ω → Fin ℓ) (bit : Ω → Fin ℓ → Bool)
    (hmeas : ∀ ω, Measurable (fun i ↦ bit ω i))
    (huniform : ∀ i, HasLaw (fun ω ↦ bit ω i) uniformBitLaw P)
    (hindep : iIndepFun (fun i ω ↦ bit ω i) P)
    (hbitAtMeas : Measurable (fun ω ↦ bit ω (step ω)))
    (hbitAtLaw : HasLaw (fun ω ↦ bit ω (step ω)) uniformBitLaw P) :
    RandomBitInstruction Ω :=
  ⟨ℓ, P, isProbabilityMeasure, step, bit, hmeas, huniform, hindep, hbitAtMeas, hbitAtLaw⟩

/-- The bundled instruction constructed by `ofStep` satisfies the source property of
Definition 9.1.1. -/
theorem ofStep_isRandomBitInstruction (ℓ : ℕ) (P : Measure Ω)
    (isProbabilityMeasure : IsProbabilityMeasure P) (step : Ω → Fin ℓ)
    (bit : Ω → Fin ℓ → Bool)
    (hmeas : ∀ ω, Measurable (fun i ↦ bit ω i))
    (huniform : ∀ i, HasLaw (fun ω ↦ bit ω i) uniformBitLaw P)
    (hindep : iIndepFun (fun i ω ↦ bit ω i) P)
    (hbitAtMeas : Measurable (fun ω ↦ bit ω (step ω)))
    (hbitAtLaw : HasLaw (fun ω ↦ bit ω (step ω)) uniformBitLaw P) :
    IsRandomBitInstruction P isProbabilityMeasure step bit :=
  ⟨isProbabilityMeasure, hmeas, huniform, hindep, hbitAtMeas, hbitAtLaw⟩

/-- The bundled instruction satisfies `IsRandomBitInstruction` under its own measure. -/
theorem isRandomBitInstruction (R : RandomBitInstruction Ω) :
    IsRandomBitInstruction R.P R.isProbabilityMeasure R.step R.bit :=
  ⟨R.isProbabilityMeasure, R.bit_measurable, R.isUniform, R.independent, R.bitAt_measurable,
    R.bitAt_isUniform⟩

/-- The value assigned to `γ` by the executed random-bit instruction: the bit drawn at the
selected step. -/
def bitAt (R : RandomBitInstruction Ω) (ω : Ω) : Bool := R.bit ω (R.step ω)

/-- Every instruction draw is sampled from the uniform distribution on `{0, 1}`. -/
theorem hasLaw_bit (R : RandomBitInstruction Ω) (i : Fin R.ℓ) :
    HasLaw (fun ω ↦ R.bit ω i) uniformBitLaw R.P :=
  R.isUniform i

/-- The value assigned to `γ` is sampled from the uniform distribution on `{0, 1}`: the law
recorded in the field `bitAt_isUniform` of the bundled instruction. -/
theorem hasLaw_bitAt (R : RandomBitInstruction Ω) : HasLaw R.bitAt uniformBitLaw R.P :=
  R.bitAt_isUniform

/-- The realized bit assigned to `γ` is measurable: the field `bitAt_measurable` of the bundled
instruction. -/
theorem measurable_bitAt (R : RandomBitInstruction Ω) : Measurable R.bitAt :=
  R.bitAt_measurable

/-- The realized bit `bitAt` is the displayed bit `bit · (step ·)`. -/
theorem bitAt_def (R : RandomBitInstruction Ω) (ω : Ω) :
    R.bitAt ω = R.bit ω (R.step ω) := sorry

/-- The step-indexed bit family of the bundled instruction is jointly independent. -/
theorem isIndependent (R : RandomBitInstruction Ω) : iIndepFun (fun i ω ↦ R.bit ω i) R.P :=
  R.independent

/-- Branching of an execution path by the realized random bit, the operational reading of
`γ ← RAND` inside an execution of length `ℓ`. -/
def extend (R : RandomBitInstruction Ω) (ω : Ω) (w : ExecutionPath R.ℓ) :
    ExecutionPath (R.ℓ + 1) :=
  ExecutionPath.extend w (R.bitAt ω)

/-- The first `ℓ` bits of a path extended by the random bit are the bits of the original path. -/
theorem extend_castSucc (R : RandomBitInstruction Ω) (ω : Ω) (w : ExecutionPath R.ℓ)
    (i : Fin R.ℓ) : R.extend ω w (Fin.castSucc i) = w i := sorry

/-- The last bit of a path extended by the random bit is the realized random bit. -/
theorem extend_last (R : RandomBitInstruction Ω) (ω : Ω) (w : ExecutionPath R.ℓ) :
    R.extend ω w (Fin.last R.ℓ) = R.bitAt ω := sorry

end RandomBitInstruction

end ProbabilisticAlgorithm

end
