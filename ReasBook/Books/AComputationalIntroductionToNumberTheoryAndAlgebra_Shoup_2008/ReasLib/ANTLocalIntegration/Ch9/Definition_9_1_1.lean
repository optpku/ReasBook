/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.RandomIntRAM

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch9.Definition_9_1_1_RandomBit

/-!
# Random-bit instructions (§9.1, Definition 9.1.1)

The instruction `γ ← RAND` assigns to `γ` a value sampled uniformly from `{0, 1}`,
independently of the execution of all other random-bit instructions. The reusable law, property,
and bundled instruction live in `Ch9.Definition_9_1_1_RandomBit`; this file keeps the
source-facing entry: the value assigned to `γ` and its two defining properties.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace ProbabilisticAlgorithm

universe u

/-- Definition 9.1.1: the value assigned to `γ` by the instruction `γ ← RAND`, embedded in a run
with `ℓ` random-bit instructions. At sample point `ω` the executed instruction is `R.step ω`,
and it assigns to `γ` the bit `R.bit ω (R.step ω)`. The bundled instruction records that every
draw is uniform on `{0, 1}` and that the draws are jointly independent. -/
def randomBitAssignment {Ω : Type u} [MeasurableSpace Ω] (R : RandomBitInstruction Ω)
    (ω : Ω) : Bool :=
  R.bitAt ω

/-- Definition 9.1.1, normal form: the value assigned to `γ` at `ω` is the bit at the executed
random-bit instruction, `R.bit ω (R.step ω)`. -/
theorem randomBitAssignment_apply {Ω : Type u} [MeasurableSpace Ω] (R : RandomBitInstruction Ω)
    (ω : Ω) : randomBitAssignment R ω = R.bit ω (R.step ω) := sorry

/-- Definition 9.1.1 (1): executing `γ ← RAND` assigns to `γ` a value sampled from the uniform
distribution on `{0, 1}`. -/
theorem randomBitAssignment_hasLaw {Ω : Type u} [MeasurableSpace Ω] (R : RandomBitInstruction Ω) :
    HasLaw (randomBitAssignment R) uniformBitLaw R.P :=
  R.bitAt_isUniform

/-- Definition 9.1.1 (2): the execution of `γ ← RAND` is independent of the execution of all
other random-bit instructions, i.e. the step-indexed instruction draws are jointly independent
under the probability measure `R.P`. -/
theorem randomBitAssignment_isIndependent {Ω : Type u} [MeasurableSpace Ω]
    (R : RandomBitInstruction Ω) : iIndepFun (fun i ω ↦ R.bit ω i) R.P :=
  R.independent

end ProbabilisticAlgorithm

end

@[expose] public section
namespace ANTLocal.RandomIntRAM

/-- At an executed bit instruction, the next bit has the same fresh fair law
for every prior RAM state. All other memory cells are unchanged. -/
theorem step_at_random_bit (program : Program) (oracles : Oracles) (s : State)
    (dest : IntRAM.Destination) (a : ℕ) (hs : s.status = .running)
    (hpc : program[s.core.pc]? = some (.bit dest))
    (ha : IntRAM.address s.core.memory dest = some a) :
    step program oracles s =
      (PMF.uniformOfFintype (Fin 2)).map (fun b =>
        ⟨⟨s.core.pc+1, Function.update s.core.memory a (b.val : ℤ)⟩, .running, s.time+1⟩) := by sorry

end ANTLocal.RandomIntRAM
