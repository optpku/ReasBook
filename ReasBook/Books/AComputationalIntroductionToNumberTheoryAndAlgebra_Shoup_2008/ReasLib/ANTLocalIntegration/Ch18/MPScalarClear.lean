/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch18.MPRoundPath
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.BerlekampMachine.PhaseIsolation

@[expose] public section
open ANTLocal.Computation ANTLocal.Ch20.EDFMachine
open ANTLocal.Ch20.Berlekamp.Handoff
namespace ANTLocal.Ch18.MPReal
variable {F : Type*}

def resetEven (n : ℕ) : List NatCommand :=
  (List.range n).map (fun i => .constant (evenCell i) 0)

@[simp] theorem resetEven_length (n : ℕ) : (resetEven n).length=n := by simp [resetEven]

theorem resetEven_nat (n : ℕ) (s : State F) (j : ℕ) :
    (controlState (resetEven n) s).naturals j =
      if j%2=0 ∧ j/2<n then 0 else s.naturals j := by
  induction n with
  | zero => simp [resetEven,controlState]
  | succ n ih =>
    have eq : controlState (resetEven (n+1)) s =
        NatCommand.apply (.constant (evenCell n) 0) (controlState (resetEven n) s) := by
      simp [resetEven,List.range_succ,controlState,List.foldl_append]
    rw [eq]
    change Function.update (controlState (resetEven n) s).naturals (evenCell n) 0 j = _
    by_cases same : j=evenCell n
    · subst j
      simp [evenCell]
    · rw [Function.update_of_ne same,ih]
      have hiff : (j%2=0 ∧ j/2<n) ↔ (j%2=0 ∧ j/2<n+1) := by
        unfold evenCell at same
        omega
      simp only [hiff]

theorem resetEven_frame (n : ℕ) (s : State F) :
    let z:=controlState (resetEven n) s
    z.pc=s.pc+n ∧ z.status=s.status ∧ z.fields=s.fields ∧
      z.fieldOps=s.fieldOps ∧ z.fieldSpace=s.fieldSpace ∧
      (∀ i, z.naturals (oddCell i)=s.naturals (oddCell i)) := by
  obtain ⟨pc,lv,fs,op,sp⟩ := controlledState_frame (resetEven n) s
  exact ⟨by simpa using pc,lv,fs,op,sp,fun i => by rw [resetEven_nat]; simp [oddCell]⟩

/-- Erase all virtual natural registers while leaving every protected odd
register unchanged. A finite-support bound closes the infinite memory tail. -/
theorem resetEven_all (n : ℕ) (s : State F)
    (upper : ∀ j, 2*n≤j → s.naturals j=0) :
    ∀ i, (controlState (resetEven n) s).naturals (evenCell i)=0 := by
  intro i
  rw [resetEven_nat]
  by_cases h : i<n
  · simp [evenCell,h]
  · simp [evenCell,h,upper (evenCell i) (by unfold evenCell;omega)]

end ANTLocal.Ch18.MPReal
end
