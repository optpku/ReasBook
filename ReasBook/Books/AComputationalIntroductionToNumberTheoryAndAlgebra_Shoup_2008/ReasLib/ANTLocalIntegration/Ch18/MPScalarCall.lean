/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch18.MPScalarOutput
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.BerlekampMachine.PhaseIsolation
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.EqualDegree.Shadow
import all AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch18.Theorem_18_3_3_AlgorithmMP

@[expose] public section
open Polynomial ANTLocal.Computation ANTLocal.Ch20.EDFMachine
open ANTLocal.Ch20.Berlekamp.Handoff
namespace ANTLocal.Ch18.MPScalar
variable {F : Type*} [Field F]

private theorem path_with_charge {P : Program} {s z : State F} {n : ℕ} (p : DetPath P s z n) (fee : ℕ) :
    DetPath P (withPriorCharge fee s) (withPriorCharge fee z) n := by
  induction p with
  | nil s => exact .nil _
  | cons fetch tick _ ih => exact .cons fetch ((step_prior_charge _ _ _).trans (congrArg _ tick)) ih

/-- Invoke the verified scalar program at an arbitrary address on the actual
random tape. Its workspace is even, and the odd cells and upper odd controls
are protected, so the caller keeps the input matrix and current polynomial.
The returned field-operation count includes any costs from prior rounds. -/
theorem scalar_call (P : Program) (entry ret cap : ℕ) (z : ℕ → F) (M : ℕ)
    (hn : sequenceMinpoly (F := F) z≠0) (hb : (sequenceMinpoly (F := F) z).natDegree≤M)
    (s : State F) (loc : Placed P entry (bankCode entry ret scalarProgram))
    (kn : ℕ → ℕ) (kf : ℕ → F)
    (init : Banked entry ret cap kn kf
      (FieldRAM.initial (polynomialInput [] [(X : F[X])^(2*M),reversedSamples M z])) {s with fieldOps:=0}) :
    let N:=2*M+1
    ∃ n u, DetPath P s u n ∧ u.pc=ret ∧ u.status=.running ∧ u.naturals (evenCell 0)=0 ∧
      u.naturals (evenCell 1)=(sequenceMinpoly (F := F) z).natDegree+1 ∧
      (∀ i ≤ (sequenceMinpoly (F := F) z).natDegree,
        u.fields (evenCell i)=(sequenceMinpoly (F := F) z).coeff i) ∧
      (∀ i, 3 ≤ i → u.naturals (oddCell i)=kn i) ∧ (∀ i, u.fields (oddCell i)=kf i) ∧
      u.fieldOps ≤ s.fieldOps+(1+(2*N)*(10*N)+2*N+2) ∧
      u.fieldSpace ≤ max cap (2*(2*N+2+2*(N+1))) := by
  let I:=polynomialInput [] [(X : F[X])^(2*M),reversedSamples M z]
  obtain ⟨fuel,ops,space,⟨done,answer,opEq,spEq⟩,cost,room⟩ := scalarProgram_correct z hn hb
  let v:=FieldRAM.run scalarProgram I fuel
  change v.status=.done at done
  obtain ⟨j,w,path,endState⟩ := bank_run scalarProgram P I _ loc init fuel
    (by change v.status≠.fault; rw [done]; decide)
  let u:=withPriorCharge s.fieldOps w
  have head : withPriorCharge s.fieldOps {s with fieldOps:=0}=s := by simp [withPriorCharge]
  have trace := path_with_charge path s.fieldOps
  rw [head] at trace
  have lengths:=congrArg (fun x : FieldRAM.Output F ↦ (x.naturals.length,x.fields.length)) answer
  change _ = (List.length ([] : List ℕ),(polynomialCoefficients _).length) at lengths
  simp only [FieldRAM.readOutput,List.length_ofFn,polynomialCoefficients,List.length_nil,Prod.mk.injEq] at lengths
  refine ⟨j,u,trace,by change w.pc=ret; have hpc : w.pc=(if v.status=.done then ret else phasePc entry v.pc) := endState.pc; simpa [done] using hpc,endState.live,
    (endState.nat 0).trans lengths.1,(endState.nat 1).trans lengths.2,?_,
    endState.keptNat,endState.keptField,?_,?_⟩
  · intro i hi
    have vlen : i<v.naturals 1 := by rw [lengths.2]; omega
    have item:=congrArg (fun x : FieldRAM.Output F ↦ x.fields[i]?) answer
    change (FieldRAM.readOutput v).fields[i]? = (polynomialCoefficients _)[i]? at item
    simp only [FieldRAM.readOutput,polynomialCoefficients,List.getElem?_ofFn,dif_pos vlen,
      dif_pos (Nat.lt_succ_of_le hi),Option.some.injEq] at item
    exact (endState.field i).trans item
  · change w.fieldOps+s.fieldOps≤_
    rw [endState.cost,opEq]
    omega
  · exact endState.space.trans (max_le_max_left _ (Nat.mul_le_mul_left 2 (spEq.le.trans room)))

end ANTLocal.Ch18.MPScalar
