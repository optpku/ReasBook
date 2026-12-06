/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch3.Theorem_3_7_3_SignedProgram
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch3.Theorem_3_7_3_SignedHalt
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch3.Theorem_3_7_3_MulProgram
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch3.Theorem_3_7_3_ProductHalt
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch3.Theorem_3_7_3_FloorProgram
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.IntRAM
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch3.Notation_3_4_2_QuoRem
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch3.Assumption_3_3_1_InputOutput

/-! Printed Theorem 3.3. Each bound is uniform for the indicated operation and concerns
an actual halting integer RAM program on serialized signed digit inputs. -/

@[expose] public section

namespace Ch3

open ANTLocal.IntRAM
open Machine

/-- The legacy memory-layout predicate, tied to the actual final state reached by the machine. -/
def Computes (Δ : RAM.IO) (a b : ℤ) (v : ℤ × ℤ) : Prop :=
  ∃ steps : ℕ, ∃ finalState : ℕ × (ℕ → ℤ),
    Δ.ram.runsInSteps steps (0, Δ.initialMemory (a, b)) finalState ∧
    Δ.ram.program finalState.1 = Instr.halt ∧
    RAM.output finalState.2 Δ.outputCells = (Δ.format (ℤ × ℤ)).encode v

theorem add_sub_computable :
    ∃ addCode subCode : ANTLocal.IntRAM.Program, ∃ C d K : ℕ, 0 < C ∧ 0 < K ∧
      ∀ a b : ℤ,
        let bound : ℝ := K * ((bitLength a : ℝ) + bitLength b)
        ComputesWithin addCode [a,b] [a+b] bound C d ∧
        ComputesWithin subCode [a,b] [a-b] bound C d := by
  let code (sub : Bool) := ANTLocal.RandomIntRAM.deterministicCode
    ((SignedArithmetic.addSubBlock sub).emit 0)
  have bound (sub : Bool) (a b : ℤ) :
      ComputesWithin (code sub) [a,b] [if sub then a-b else a+b]
        ((801:ℝ)*((bitLength a:ℝ)+bitLength b)) 17000 1 :=
    SignedArithmetic.signed_block_computes _ (SignedArithmetic.addSub_accurate sub) 200
      (fun a b => if sub then a-b else a+b)
      (fun P pc B x y => SignedArithmetic.addSubBlock_run P pc B x y sub) a b
  exact ⟨code false,code true,17000,1,801,by decide,by decide,fun a b =>
    ⟨bound false a b,bound true a b⟩⟩

theorem mul_computable :
    ∃ code : ANTLocal.IntRAM.Program, ∃ C d K : ℕ, 0 < C ∧ 0 < K ∧
      ∀ a b : ℤ,
        ComputesWithin code [a,b] [a*b] ((K : ℝ) * bitLength a * bitLength b) C d := by
  refine ⟨ANTLocal.RandomIntRAM.deterministicCode (SignedArithmetic.mulBlock.emit 0),
    17000,1,2001,by decide,by decide,?_⟩
  intro a b
  exact SignedArithmetic.product_time_computes _ SignedArithmetic.mul_accurate 2000 a b [a*b]
    (bitLength a) (bitLength b) (Nat.le_max_left ..) (Nat.le_max_left ..)
    (fun P pc B => SignedArithmetic.mulBlock_run P pc B a b)

theorem div_quotient_remainder_computable :
    ∃ code : ANTLocal.IntRAM.Program, ∃ C d K : ℕ, 0 < C ∧ 0 < K ∧
      ∀ a b : ℤ, b ≠ 0 →
        let qr := QuoRem a b
        ComputesWithin code [a,b] [qr.1,qr.2]
          ((K : ℝ) * bitLength b * bitLength qr.1) C d := by
  exact ⟨ANTLocal.RandomIntRAM.deterministicCode (SignedArithmetic.floorBlock.emit 0),
    17000,1,6513,by decide,by decide, SignedArithmetic.floorBlock_computes⟩

end Ch3
