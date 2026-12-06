/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.B2RoundSnapshot
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.B2RoundLoadHeader
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.B2RoundPoolLoad
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.B2RoundDispatch

@[expose] public section
namespace ANTLocal.Ch20.Berlekamp.RoundProgram
open Polynomial ANTLocal.Computation EDFMachine Machine B2Machine
open RoundVault RoundLoader

/-- Absolute branch destinations for the five separately verified code regions.
All gaps are unreachable from the supplied input and contain halt instructions. -/
def pad (n : ℕ) : Program := List.replicate n (det .halt)
def tape : Program :=
  frontCode ++ (pad (128-60) ++ (headerCode ++ (pad (512-169) ++
    (poolLoadCode ++ (pad (1500-535) ++ (B2Machine.dispatchCode ++ (pad (2048-1557) ++ detRoundTail)))))))
def program : FieldRAM.Program := RandomFieldRAM.deterministicCode tape

private def isDet : RandomFieldRAM.Instr → Bool
  | .deterministic _ => true
  | .uniform _ => false

private theorem restore (p : Program) (h : p.all isDet=true) :
    deterministic (RandomFieldRAM.deterministicCode p)=p := by
  induction p with
  | nil => rfl
  | cons op tail ih =>
    cases op with
    | uniform => simp [isDet] at h
    | deterministic op =>
      simp only [List.all_cons,isDet,Bool.true_and] at h
      change det op :: deterministic (RandomFieldRAM.deterministicCode tail) = _
      rw [ih h]; rfl

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2500000 in
theorem tape_eq : deterministic program=tape := restore tape (by decide)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2500000 in
theorem positive : PositiveTape program := positiveTape_of_check _ (by decide)

structure Sites : Prop where
  vault : Placed tape 0 frontCode
  header : Placed tape 128 headerCode
  pool : Placed tape 512 poolLoadCode
  dispatch : Placed tape 1500 B2Machine.dispatchCode
  tail : Placed tape 2048 detRoundTail

set_option maxRecDepth 12000 in
theorem sites : Sites := by
  have all : Placed tape 0 tape := fun i _ => by simp
  unfold tape at all
  obtain ⟨a,rest⟩ := placed_append all
  obtain ⟨_,rest⟩ := placed_append rest
  obtain ⟨b,rest⟩ := placed_append rest
  obtain ⟨_,rest⟩ := placed_append rest
  obtain ⟨c,rest⟩ := placed_append rest
  obtain ⟨_,rest⟩ := placed_append rest
  obtain ⟨d,rest⟩ := placed_append rest
  obtain ⟨_,e⟩ := placed_append rest
  simp only [length_front,headerCode_length,show poolLoadCode.length=23 from rfl,
    show B2Machine.dispatchCode.length=57 from rfl,pad,List.length_replicate,Nat.reduceSub,Nat.reduceAdd] at *
  exact ⟨a,b,c,d,e⟩

end ANTLocal.Ch20.Berlekamp.RoundProgram
end
