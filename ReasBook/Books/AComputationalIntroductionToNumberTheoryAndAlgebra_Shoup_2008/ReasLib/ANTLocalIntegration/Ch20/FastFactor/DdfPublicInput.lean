/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.FastFactor.SqrtControl
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.FastFactor.TableReload
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.B2LocalReduce
import Mathlib.Tactic

/-! Public DDF receives `[q]` and a polynomial. Install the computed `m`
before `q`, erase every temporary register, and enter the two-parameter
implementation in exactly its initial state with a relocated PC. -/
@[expose] public section
namespace ANTLocal.Ch20.FastFactor
open Polynomial ANTLocal.Computation FieldRAM
open EDFMachine (NatCommand controlState)
open Berlekamp.LocalReduction (shift)

def publicDdfStart : List NatCommand := [.constant 63 1,.sub 60 1 63]
def publicDdfClean : List NatCommand := [.add 2 1 3,.add 1 0 3,.add 0 64 3,
  .constant 60 0,.constant 63 0,.constant 64 0,.constant 85 0,.constant 86 0]
def publicDdfHeader : Program := publicDdfStart.map NatCommand.emit ++
  (sqrtControlCode 2 ++ publicDdfClean.map NatCommand.emit)
def publicDdfTape (body : Program) : Program := publicDdfHeader ++ body.map (shift 17)
def publicDdfState {F : Type*} (s : State F) : State F := {s with pc:=17+s.pc}

private theorem shifted_step {F : Type*} [Field F] (body : Program) (s : State F) :
    step (publicDdfTape body) (publicDdfState s)=publicDdfState (step body s) := by
  classical
  have read : (publicDdfTape body)[17+s.pc]?=body[s.pc]?.map (shift 17) := by
    have l : publicDdfHeader.length=17 := rfl
    simp [publicDdfTape,List.getElem?_append_right (show publicDdfHeader.length ≤ 17+s.pc by omega),l]
  by_cases go : s.status=.running
  · simp only [step,publicDdfState,go,ne_eq,not_true_eq_false,if_false,read]
    cases found : body[s.pc]? with
    | none => rfl
    | some op => cases op <;> simp [shift,nextNat,nextField,touch,Nat.add_assoc,go] <;> (split <;> simp_all)
  · simp [step,publicDdfState,go]

attribute [local irreducible] run

private theorem public_entry {F : Type*} [Field F] (body : Program) (q : ℕ) (f : F[X]) :
    ∃ boot, run (publicDdfTape body) (polynomialInput [q] [f]) boot=
      publicDdfState (initial (polynomialInput [Nat.sqrt f.natDegree+2,q] [f])) := by
  let d := f.natDegree
  let m := Nat.sqrt d+2
  let a := polynomialInput [q] [f]
  let b := polynomialInput [m,q] [f]
  let P := publicDdfTape body
  have split : ∀ i < publicDdfHeader.length, P[i]?=publicDdfHeader[i]? := fun _ hi => List.getElem?_append_left hi
  obtain ⟨p,tail⟩ := @table_placed_parts _ P _ _ 0 (show ∀ j < publicDdfHeader.length,P[0+j]?=publicDdfHeader[j]? by simpa using split)
  obtain ⟨sq,cl⟩ := table_placed_parts tail
  have first := table_controls_run P a publicDdfStart 0 0 p (by rw [run];rfl) (by rw [run];rfl)
  rw [show run P a 0=initial a by rw [run]] at first
  change run P a 2=controlState publicDdfStart (initial a) at first
  have a0 : (initial a).naturals 0=q := by simp [a,initial,polynomialInput]
  have a1 : (initial a).naturals 1=d+1 := by simp [a,d,initial,polynomialInput]
  have aTail (i : ℕ) (hi : 2 ≤ i) : (initial a).naturals i=0 := by
    change (([q,d+1] : List ℕ)[i]?).getD 0=0
    rw [List.getElem?_eq_none (by simp;omega)];rfl
  have bTail (i : ℕ) (hi : 3 ≤ i) : (initial b).naturals i=0 := by
    change (([m,q,d+1] : List ℕ)[i]?).getD 0=0
    rw [List.getElem?_eq_none (by simp;omega)];rfl
  have pre (i : ℕ) (i60 : i ≠ 60) (i63 : i ≠ 63) : (run P a 2).naturals i=(initial a).naturals i := by
    rw [first];simp [controlState,publicDdfStart,NatCommand.apply,NatCommand.effect,Function.update_of_ne,i60,i63]
  obtain ⟨sp,sl,_,_,r64,sf,so,ss,sr⟩ := sqrt_control_run P a 2 2 d sq (by rw [first];rfl) (by rw [first];rfl)
    (by rw [first];simp [controlState,publicDdfStart,NatCommand.apply,NatCommand.effect,a1])
  let T := 2+2+4*Nat.sqrt d+3
  let u := run P a T
  have old (i : ℕ) (h60 : i ≠ 60) (h63 : i ≠ 63) (h64 : i ≠ 64) (h85 : i ≠ 85) (h86 : i ≠ 86) : u.naturals i=(initial a).naturals i :=
    (sr i h63 h64 h85 h86).trans (pre i h60 h63)
  have u0 : u.naturals 0=q := (old 0 (by decide) (by decide) (by decide) (by decide) (by decide)).trans a0
  have u1 : u.naturals 1=d+1 := (old 1 (by decide) (by decide) (by decide) (by decide) (by decide)).trans a1
  have u3 : u.naturals 3=0 := (old 3 (by decide) (by decide) (by decide) (by decide) (by decide)).trans (aTail 3 (by decide))
  have endRun := table_controls_run P a publicDdfClean T 9 cl sp sl
  change run P a (T+8)=controlState publicDdfClean u at endRun
  have nm : u.naturals 64=m := r64
  let z := controlState publicDdfClean u
  have nats : z.naturals=(initial b).naturals := by
    funext i
    by_cases small : i < 3
    · interval_cases i <;> simp [z,controlState,publicDdfClean,NatCommand.apply,NatCommand.effect,u0,u1,u3,nm,b,d,m,initial,polynomialInput]
    · rw [bTail _ (by omega)]
      by_cases isTemp : i=60 ∨ i=63 ∨ i=64 ∨ i=85 ∨ i=86
      · rcases isTemp with h|h|h|h|h <;> subst i <;> rfl
      · have keep := old i (by omega) (by omega) (by omega) (by omega) (by omega)
        have q0 : z.naturals i=u.naturals i := by
          simp [z,controlState,publicDdfClean,NatCommand.apply,NatCommand.effect,
            Function.update_of_ne (show i ≠ 0 by omega),Function.update_of_ne (show i ≠ 1 by omega),
            Function.update_of_ne (show i ≠ 2 by omega),Function.update_of_ne (show i ≠ 60 by omega),
            Function.update_of_ne (show i ≠ 63 by omega),Function.update_of_ne (show i ≠ 64 by omega),
            Function.update_of_ne (show i ≠ 85 by omega),Function.update_of_ne (show i ≠ 86 by omega)]
        exact q0.trans (keep.trans (aTail _ (by omega)))
  refine ⟨T+8,?_⟩
  change run P a (T+8)=publicDdfState (initial b)
  rw [endRun]
  have ext (c v : State F) (pc : c.pc=v.pc) (ns : c.naturals=v.naturals) (fs : c.fields=v.fields)
      (st : c.status=v.status) (op : c.fieldOps=v.fieldOps) (sp : c.fieldSpace=v.fieldSpace) : c=v := by
    cases c;cases v;congr
  refine ext z (publicDdfState (initial b)) ?_ nats ?_ ?_ ?_ ?_
  · obtain ⟨p,_,_,_,_⟩ := EDFMachine.controlledState_frame publicDdfClean u
    exact p.trans (by rw [show u.pc=2+7 from sp];rfl)
  · change u.fields=(initial b).fields;rw [show u.fields=(run P a 2).fields from sf,first];rfl
  · exact sl
  · change u.fieldOps=_;rw [show u.fieldOps=(run P a 2).fieldOps from so,first];rfl
  · change u.fieldSpace=_;rw [show u.fieldSpace=(run P a 2).fieldSpace from ss,first];rfl

/-- The public one-argument entry simulates any two-argument DDF computation,
including its complete output and exact original field-operation/space limits. -/
theorem ddf_public_input {F : Type*} [Field F] (body : Program) (q : ℕ) (f : F[X])
    (out : Output F) (ops space : ℕ)
    (h : ComputesWithWorkspace body (polynomialInput [Nat.sqrt f.natDegree+2,q] [f]) out ops space) :
    ComputesWithWorkspace (publicDdfTape body) (polynomialInput [q] [f]) out ops space := by
  obtain ⟨boot,start⟩ := public_entry body q f
  let a := polynomialInput [q] [f]
  let b := polynomialInput [Nat.sqrt f.natDegree+2,q] [f]
  have same (i : ℕ) : run (publicDdfTape body) a (boot+i)=publicDdfState (run body b i) := by
    induction i with
    | zero => rw [Nat.add_zero,run];exact start
    | succ i ih => rw [Nat.add_succ,run,ih,run,shifted_step]
  obtain ⟨time,count,mem,run0,maxOps,maxMem⟩ := h
  refine ⟨boot+time,count,mem,?_,maxOps,maxMem⟩
  unfold Executes at run0 ⊢
  change (run (publicDdfTape body) a (boot+time)).status=_ ∧ _
  rw [same];exact run0

end ANTLocal.Ch20.FastFactor
