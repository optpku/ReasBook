/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.EqualDegree.Move

@[expose] public section
namespace ANTLocal.Ch20.EDFMachine
open ANTLocal.Computation

inductive NatCommand where
  | constant (dst value : ℕ)
  | add (dst a b : ℕ)
  | sub (dst a b : ℕ)
  | mul (dst a b : ℕ)
  | div (dst a b : ℕ)
  | load (dst addr : ℕ)
  | store (addr src : ℕ)

def NatCommand.emit : NatCommand → Instr
  | .constant d v => .natConst d v
  | .add d a b => .natAdd d a b
  | .sub d a b => .natSub d a b
  | .mul d a b => .natMul d a b
  | .div d a b => .natDiv d a b
  | .load d a => .natLoad d a
  | .store a v => .natStore a v

def NatCommand.effect (m : ℕ → ℕ) : NatCommand → ℕ → ℕ
  | .constant d v => Function.update m d v
  | .add d a b => Function.update m d (m a+m b)
  | .sub d a b => Function.update m d (m a-m b)
  | .mul d a b => Function.update m d (m a*m b)
  | .div d a b => Function.update m d (m a/m b)
  | .load d a => Function.update m d (m (m a))
  | .store a v => Function.update m (m a) (m v)

def NatCommand.apply {F : Type*} (cmd : NatCommand) (s : State F) : State F :=
  {s with pc:=s.pc+1, naturals:=cmd.effect s.naturals}

def NatCommand.copy (dst src : ℕ) : NatCommand := .add dst src ctlZero

def controlCode (cs : List NatCommand) : Program := cs.map (det ∘ NatCommand.emit)

def controlState {F : Type*} (cs : List NatCommand) (s : State F) : State F :=
  cs.foldl (fun m cmd => cmd.apply m) s

theorem controlledState_frame {F : Type*} (cs : List NatCommand) (s : State F) :
    let z := controlState cs s
    z.pc=s.pc+cs.length ∧ z.status=s.status ∧ z.fields=s.fields ∧
      z.fieldOps=s.fieldOps ∧ z.fieldSpace=s.fieldSpace := by
  induction cs generalizing s with
  | nil => simp [controlState]
  | cons cmd cs ih =>
    obtain ⟨p,r,v,c,a⟩ := ih (cmd.apply s)
    exact ⟨by simpa only [controlState,List.foldl_cons,NatCommand.apply,Nat.add_assoc,
      List.length_cons,Nat.add_comm 1 cs.length] using p,r,v,c,a⟩

theorem control_run {F : Type*} [Field F] (P : Program) (entry : ℕ) (cs : List NatCommand)
    (s : State F) (loc : Placed P entry (controlCode cs))
    (pc : s.pc=entry) (ready : s.status=.running) :
    DetPath P s (controlState cs s) cs.length := by
  induction cs generalizing entry s with
  | nil => exact .nil s
  | cons cmd cs ih =>
    have positioned : Placed P entry ([det cmd.emit]++controlCode cs) := loc
    obtain ⟨head,rest⟩ := placed_append positioned
    have pick : P[entry]?=some (det cmd.emit) := by simpa using head 0 (by simp)
    have fetch : P[s.pc]?=some (det cmd.emit) := by simpa [pc] using pick
    have once : DetPath P s (cmd.apply s) 1 := by
      apply DetPath.one fetch
      rw [FieldRAM.step,if_neg (by simpa using ready),det_fetch fetch]
      cases cmd <;> rfl
    have further := ih (entry+1) (cmd.apply s) rest (by simp [NatCommand.apply,pc]) ready
    simpa only [controlState,List.foldl_cons,List.length_cons,Nat.add_comm] using once.trans further

end ANTLocal.Ch20.EDFMachine
end
