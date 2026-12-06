/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.FastFactor.TablePointers
import Mathlib.Tactic

/-! Contiguous moves in the DDF loop using its existing deterministic buffer
instructions. Caller registers and all cells outside the destination survive. -/
@[expose] public section
namespace ANTLocal.Ch20.FastFactor
open ANTLocal.Computation.FieldRAM EDFMachine DdfMachine Proposal.RIP

/-- The three caller registers designate the destination, source and count.
The appended six-instruction buffer does actual indirect memory access. -/
def tableMoveSetup (d s c : ℕ) : List NatCommand :=
  [.constant 62 0,.constant 63 1,.add 67 d 62,.add 68 s 62,.add 69 c 62]

def tableMoveCode (e d s c : ℕ) (copy : Bool) : ANTLocal.Computation.FieldRAM.Program :=
  ((tableMoveSetup d s c).map NatCommand.emit) ++ bufferTape (e+5) copy

attribute [local irreducible] run

structure TableMoveResult {F : Type*} [Field F] (s z : ANTLocal.Computation.FieldRAM.State F) (e dst src n : ℕ) (copy : Bool) : Prop where
  pc : z.pc=e+11
  live : z.status=.running
  ops : z.fieldOps=s.fieldOps
  space : z.fieldSpace ≤ max s.fieldSpace (if copy then max (dst+n) (src+n) else dst+n)
  out : ∀ i < n, z.fields (dst+i)=if copy then s.fields (src+i) else 0
  frame : ∀ i, (i < dst ∨ dst + n ≤ i) → z.fields i=s.fields i
  regs : ∀ i, i ≠ 62 → i ≠ 63 → i ≠ 67 → i ≠ 68 → i ≠ 69 → z.naturals i=s.naturals i

theorem table_move_run {F : Type*} [Field F] [Fintype F] (P : ANTLocal.Computation.FieldRAM.Program)
    (x : Input F) (t e d s c dst src n : ℕ) (copy : Bool) (hd : 69 < d) (hs : 69 < s) (hc : 69 < c)
    (apart : copy=true → dst+n ≤ src ∨ src+n ≤ dst)
    (site : ∀ j < 11, P[e+j]?=(tableMoveCode e d s c copy)[j]?)
    (pc : (run P x t).pc=e) (live : (run P x t).status=.running)
    (rd : (run P x t).naturals d=dst) (rs : (run P x t).naturals s=src)
    (rc : (run P x t).naturals c=n) :
    TableMoveResult (run P x t) (run P x ((t+5)+(6*n+1))) e dst src n copy := by
  have len : (tableMoveSetup d s c).length=5 := rfl
  have head j (hj : j < (tableMoveSetup d s c).length) : P[e+j]?=((tableMoveSetup d s c).map NatCommand.emit)[j]? := by
    rw [site j (by omega),tableMoveCode,List.getElem?_append_left (by simpa using hj)]
  have tail j (hj : j < 6) : P[(e+5)+j]?=(bufferTape (e+5) copy)[j]? := by
    rw [Nat.add_assoc,site _ (by omega),tableMoveCode,List.getElem?_append_right (by simp [len])]
    simp [len]
  have ran := table_controls_run P x (tableMoveSetup d s c) t e head pc live
  rw [len] at ran
  obtain ⟨cp,cl,cf,co,cw⟩ := controlledState_frame (tableMoveSetup d s c) (run P x t)
  rw [←ran] at cp cl cf co cw
  have ready : BufferEntry (run P x (t+5)) (e+5) dst src n := by
    refine ⟨cp.trans (by rw [len,pc]),cl.trans live,?_,?_,?_,?_,?_⟩
    all_goals rw [ran]
    all_goals simp [controlState,tableMoveSetup,NatCommand.apply,NatCommand.effect,Function.update_of_ne,
      rd,rs,rc,show d ≠ 62 by omega,show d ≠ 63 by omega,show s ≠ 62 by omega,show s ≠ 63 by omega,
      show s ≠ 67 by omega,show c ≠ 62 by omega,show c ≠ 63 by omega,show c ≠ 67 by omega,show c ≠ 68 by omega]
  have out := buffer_on_run P x (t+5) (e+5) dst src n copy tail ready apart
  refine ⟨out.pc,out.live,out.charge.trans co,?_,?_,?_,?_⟩
  · simpa only [cw] using out.room
  · intro j hj
    rw [out.output j hj,cf]
  · intro j hj
    exact (out.frame j hj).trans (congrFun cf _)
  · intro j j62 j63 j67 j68 j69
    rw [out.registers j j67 j68 j69,ran]
    simp [controlState,tableMoveSetup,NatCommand.apply,NatCommand.effect,Function.update_of_ne,j62,j63,j67,j68,j69]

end ANTLocal.Ch20.FastFactor
