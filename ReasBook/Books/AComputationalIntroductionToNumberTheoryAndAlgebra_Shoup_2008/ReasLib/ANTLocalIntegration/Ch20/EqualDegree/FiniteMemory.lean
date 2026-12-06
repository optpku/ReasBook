/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.RandomFieldRAM
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.EqualDegree.FiniteMemoryCore
import Mathlib.Tactic.IntervalCases

@[expose] public section
namespace ANTLocal.Ch20.EDFMachine
open ANTLocal.Computation ANTLocal.Computation.FieldRAM

theorem FiniteMemory.randomStep {F : Type*} [Field F] [Fintype F] (code : RandomFieldRAM.Program)
    {s z : State F} (hs : FiniteMemory s) (hz : z ∈ (RandomFieldRAM.step code s).support) :
    FiniteMemory z := by
  classical
  by_cases live : s.status=.running
  · cases found : code[s.pc]? with
    | none =>
      have eq : z=FieldRAM.step (RandomFieldRAM.deterministicCode code) s := by
        simpa [RandomFieldRAM.step,live,found] using hz
      exact eq ▸ hs.step _
    | some op =>
      cases op with
      | uniform addr =>
        have h : z∈((PMF.uniformOfFintype F).map
            (fun a ↦ FieldRAM.nextField s (s.naturals addr) a [] 0)).support := by
          simpa [RandomFieldRAM.step,live,found] using hz
        obtain ⟨a,_,rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp h
        exact hs.nextField _ _ _ _
      | deterministic op =>
        have eq : z=FieldRAM.step (RandomFieldRAM.deterministicCode code) s := by
          simpa [RandomFieldRAM.step,live,found] using hz
        exact eq ▸ hs.step _
  · have eq : z=s := by simpa [RandomFieldRAM.step,live] using hz
    exact eq ▸ hs

theorem finiteMemory_of_randomRun {F : Type*} [Field F] [Fintype F] (code : RandomFieldRAM.Program)
    (input : Input F) (n : ℕ) {s : State F} (hs : s∈(RandomFieldRAM.run code input n).support) :
    FiniteMemory s := by
  induction n generalizing s with
  | zero =>
    have eq : s=FieldRAM.initial input := by simpa [RandomFieldRAM.run] using hs
    exact eq ▸ FiniteMemory.initial input
  | succ n ih =>
    rw [RandomFieldRAM.run] at hs
    obtain ⟨prev,hprev,hstep⟩ := (PMF.mem_support_bind_iff _ _ _).mp hs
    exact (ih hprev).randomStep code hstep

end ANTLocal.Ch20.EDFMachine
end
