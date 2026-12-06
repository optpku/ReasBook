/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.FastFactor.BatchLayout
import Mathlib.Tactic

/-! Free row moves convert the producer's `h²` stride to the DDF reader's
`d+1` stride. Zero-index baby `X` occupies the first baby destination. -/
@[expose] public section
namespace ANTLocal.Ch20.FastFactor
open ANTLocal.Computation.FieldRAM EDFMachine

def copyPorts (giant : Bool) : List NatCommand := if giant then batchGiantSetup else batchBabySetup
def batchCopyCode (e : ℕ) (giant : Bool) : ANTLocal.Computation.FieldRAM.Program :=
  ((copyPorts giant).map NatCommand.emit) ++ relocateRowsCode (e+3)
def batchCopyDest (w : TableLayout) (giant : Bool) := if giant then w.A else w.B+w.n
def batchCopySource (w : TableLayout) (h p : ℕ) (giant : Bool) := if giant then p+w.m*(h*h) else p+h*h

attribute [local irreducible] run

theorem batch_copy_run {F : Type*} [Field F] [Fintype F] (P : ANTLocal.Computation.FieldRAM.Program)
    (x : Input F) (t e h p : ℕ) (w : TableLayout) (isG : Bool) (m : w.m=h+1)
    (stride : w.n ≤ h*h) (above : w.cap ≤ p)
    (site : ∀ j < 21, P[e+j]?=(batchCopyCode e isG)[j]?)
    (ports : BatchPorts (run P x t) w h p) (pc : (run P x t).pc=e) (live : (run P x t).status=.running) :
    ∃ ticks, let s := run P x t
             let z := run P x (t+ticks)
             let A := batchCopyDest w isG
             let B := batchCopySource w h p isG
             z.pc=e+21 ∧ z.status=.running ∧ BatchPorts z w h p ∧
             (∀ j < h, ∀ i < w.n, z.fields (A+j*w.n+i)=s.fields (B+j*(h*h)+i)) ∧
             (∀ j, (j < A ∨ A+h*w.n ≤ j) → z.fields j=s.fields j) ∧ z.fieldOps=s.fieldOps ∧
             z.fieldSpace ≤ max s.fieldSpace (p+(w.m+h)*(h*h)) := by
  have len : (copyPorts isG).length=3 := by cases isG <;> rfl
  have head i (hi : i < (copyPorts isG).length) : P[e+i]?=((copyPorts isG).map NatCommand.emit)[i]? := by
    rw [site _ (by omega),batchCopyCode,List.getElem?_append_left (by simpa using hi)]
  have tail i (hi : i < 18) : P[(e+3)+i]?=(relocateRowsCode (e+3))[i]? := by
    rw [Nat.add_assoc,site _ (by omega),batchCopyCode,List.getElem?_append_right (by simp [len])];simp [len]
  have go := table_controls_run P x (copyPorts isG) t e head pc live
  rw [len] at go
  obtain ⟨pp,ll,fl,op,sp⟩ := controlledState_frame (copyPorts isG) (run P x t)
  rw [←go,len,pc] at pp
  rw [←go] at ll fl op sp
  let D := batchCopyDest w isG
  let A := batchCopySource w h p isG
  have rr j (x90 : j ≠ 90) (x91 : j ≠ 91) (x94 : j ≠ 94) : (run P x (t+3)).naturals j=(run P x t).naturals j := by
    rw [go];cases isG <;> simp [controlState,copyPorts,batchBabySetup,batchGiantSetup,NatCommand.apply,NatCommand.effect,
      Function.update_of_ne,x90,x91,x94]
  have beg : (run P x (t+3)).naturals 90=D ∧ (run P x (t+3)).naturals 91=A ∧ (run P x (t+3)).naturals 94=h := by
    rw [go];cases isG <;> simp [D,A,batchCopyDest,batchCopySource,controlState,copyPorts,batchBabySetup,batchGiantSetup,
      NatCommand.apply,NatCommand.effect,ports.zero,ports.dstG,ports.dstB,ports.srcG,ports.srcB,ports.row,ports.count]
  obtain ⟨dd,aa,cc⟩ := beg
  have dst : D+h*w.n ≤ w.cap := by
    have wb : w.B=w.A+h*w.n := by simp [TableLayout.B,m]
    have stop : w.cap=w.B+w.n+h*w.n := by rw [TableLayout.cap,m,Nat.succ_mul];omega
    cases isG <;> simp only [D,batchCopyDest,Bool.false_eq_true,if_false,if_true] <;> omega
  have src : p ≤ A := by cases isG <;>simp [A,batchCopySource]
  obtain ⟨dt,pe,le,vals,keep,ops,space,zero,nats⟩ := relocate_rows_run P x (t+3) (e+3) D A w.n (h*h) h stride
    (by omega) tail pp (ll.trans live) ((rr 62 (by decide) (by decide) (by decide)).trans ports.zero) dd aa
    ((rr 92 (by decide) (by decide) (by decide)).trans ports.width)
    ((rr 93 (by decide) (by decide) (by decide)).trans ports.stride) cc
  refine ⟨3+dt,?_⟩;dsimp only;rw [←Nat.add_assoc t]
  refine ⟨pe,le,ports.transfer zero (fun j choices => (nats j (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega)).trans (rr j (by omega) (by omega) (by omega))),?_,?_,ops.trans op,?_⟩
  · intro j hj i hi
    exact (vals j hj i hi).trans (congrFun fl _)
  · intro j hj
    exact (keep j hj).trans (congrFun fl _)
  · have last : A+h*(h*h) ≤ p+(w.m+h)*(h*h) := by
      rw [Nat.add_mul];cases isG <;> simp only [A,batchCopySource,Bool.false_eq_true,if_false,if_true]
      · have wm : h*h ≤ w.m*(h*h) := by calc
            _ = 1*(h*h) := by simp
            _ ≤ _ := Nat.mul_le_mul_right _ w.blockPositive
        omega
      · omega
    rw [sp] at space
    apply space.trans (max_le_max_left _ (max_le _ last))
    omega

end ANTLocal.Ch20.FastFactor
