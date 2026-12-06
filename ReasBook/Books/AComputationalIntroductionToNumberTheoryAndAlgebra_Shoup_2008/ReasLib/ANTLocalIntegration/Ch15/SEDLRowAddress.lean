/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch15.SEDLTable
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch15.SEDLControl
import Mathlib.Tactic

/-! Row and pivot address calculations for the bounded RAM elimination loop. -/
@[expose] public section
namespace ANTLocal.Ch15.SEDLElim
open ANTLocal.IntRAM AKS.IntProgram
open ANT.Ch4.AdaptiveDivision.StoreSafety
open Control

inductive RowAddressRole where
  | target
  | pivot

def RowAddressRole.index : RowAddressRole → ℕ | .target => 226 | .pivot => 203
def RowAddressRole.basePort : RowAddressRole → ℕ | .target => 232 | .pivot => 233
def RowAddressRole.cellPort : RowAddressRole → ℕ | .target => 215 | .pivot => 230

/-- Compute the row base and selected coefficient addresses from the physical
table base, row stride, column stride, and live row/column indices. -/
def rowAddressCommands (r : RowAddressRole) : List Cmd :=
  [times r.index 194 r.basePort, Control.plus 237 r.basePort r.basePort,
   times 228 186 r.cellPort, Control.plus r.basePort r.cellPort r.cellPort]

theorem row_addresses (r : RowAddressRole) {P : Program} {pc w n cols tab flags B i c : ℕ}
    {m : Memory} (loc : Placed P pc (tape (rowAddressCommands r)))
    (L : TableLayout w n cols tab flags B) (ports : ProgramPorts m w n cols tab flags)
    (idx : m r.index = (i : ℤ)) (col : m 228 = (c : ℤ))
    (hi : i < n) (hc : c < cols) (safe : StoreBound B m) :
    ∃ s, BoundedPath P ⟨pc,m⟩ ⟨pc+4,s⟩ 4 B ∧
      s r.basePort = (rowBase tab w cols i : ℤ) ∧ s r.cellPort = (entry tab w cols i c : ℤ) ∧
      ∀ j, j ≠ r.basePort → j ≠ r.cellPort → s j = m j := by
  have room := entry_room L hi hc
  have lim := L.endFlags
  unfold entry colAddr rowBase at room
  have bounds : i*(cols*(2*w)) ≤ B ∧ tab+i*(cols*(2*w)) ≤ B ∧
      c*(2*w) ≤ B ∧ tab+i*(cols*(2*w))+c*(2*w) ≤ B := by omega
  have raw :
      ((i*(cols*(2*w)) : ℕ) : ℤ).natAbs ≤ B ∧
      ((tab+i*(cols*(2*w)) : ℕ) : ℤ).natAbs ≤ B ∧
      ((c*(2*w) : ℕ) : ℤ).natAbs ≤ B ∧
      ((tab+i*(cols*(2*w))+c*(2*w) : ℕ) : ℤ).natAbs ≤ B := bounds
  push_cast at raw
  let s := eval (rowAddressCommands r) m
  have fit : Fits B (rowAddressCommands r) m := by
    cases r <;> simp_all [rowAddressCommands,RowAddressRole.index,RowAddressRole.basePort,
      RowAddressRole.cellPort,Fits,Cmd.apply,Cmd.value,Control.plus,times,Op.apply,Arg.read,
      ports.step,ports.stride,ports.table]
  have coords : s r.basePort = (rowBase tab w cols i : ℤ) ∧ s r.cellPort = (entry tab w cols i c : ℤ) := by
    cases r <;> simp_all [s, rowAddressCommands, RowAddressRole.index, RowAddressRole.basePort,
      RowAddressRole.cellPort, eval, Cmd.apply, Cmd.value, Control.plus, times, Op.apply, Arg.read,
      ports.step, ports.stride, ports.table, entry, colAddr, rowBase]
  refine ⟨s, execute P pc B m (rowAddressCommands r) loc fit safe, coords.1, coords.2, ?_⟩
  intro j hbase hcell
  apply frame
  intro cmd hcmd
  simp only [rowAddressCommands,List.mem_cons,List.not_mem_nil,or_false] at hcmd
  rcases hcmd with rfl | rfl | rfl | rfl <;> first | exact hbase | exact hcell

/-- Both address calculations prepare all ports required by the in-place row
eliminator. Pivot and target may be addressed in either part of the table. -/
def rowAndPivotAddresses : Program :=
  tape (rowAddressCommands .target) ++ tape (rowAddressCommands .pivot)

theorem address_both_rows {P : Program} {pc w n cols tab flags B i pivot c : ℕ}
    {m : Memory} (loc : Placed P pc rowAndPivotAddresses)
    (L : TableLayout w n cols tab flags B) (ports : ProgramPorts m w n cols tab flags)
    (rowIdx : m 226 = (i : ℤ)) (pivotIdx : m 203 = (pivot : ℤ)) (colIdx : m 228 = (c : ℤ))
    (hi : i < n) (hp : pivot < n) (hc : c < cols) (safe : StoreBound B m) :
    ∃ s, BoundedPath P ⟨pc,m⟩ ⟨pc+8,s⟩ 8 B ∧
      RowRegs s (entry tab w cols pivot c) (rowBase tab w cols i) (bank w 12)
        (rowBase tab w cols pivot) (bank w 14) (bank w 16) (bank w 4) w cols ∧
      s 215 = (entry tab w cols i c : ℤ) ∧
      ∀ j, j ≠ 232 → j ≠ 215 → j ≠ 233 → j ≠ 230 → s j = m j := by
  have split := placed_append (xs := tape (rowAddressCommands .target)) loc
  obtain ⟨mid, first, targetBase, targetCell, keep₁⟩ :=
    row_addresses .target split.1 L ports rowIdx colIdx hi hc safe
  have active : ProgramPorts mid w n cols tab flags :=
    ports_transport ports (fun j keep _ => keep₁ j keep.2.2.2.1 keep.2.2.1)
  have tail := split.2
  rw [show (tape (rowAddressCommands .target)).length = 4 by rfl] at tail
  obtain ⟨z, second, pivotBase, pivotCell, keep₂⟩ :=
    row_addresses .pivot tail L active ((keep₁ 203 (by decide) (by decide)).trans pivotIdx)
      ((keep₁ 228 (by decide) (by decide)).trans colIdx) hp hc
      (ANT.Ch4.InverseMachine.boundedPath_final first)
  have keep (j : ℕ) (h₁ : j ≠ 232) (h₂ : j ≠ 215) (h₃ : j ≠ 233) (h₄ : j ≠ 230) :
      z j = m j := (keep₂ j h₃ h₄).trans (keep₁ j h₁ h₂)
  refine ⟨z, ?_, ?_, (keep₂ 215 (by decide) (by decide)).trans targetCell, keep⟩
  · simpa only [Nat.add_assoc] using boundedPath_trans first second
  · constructor
    · exact pivotCell
    · exact (keep₂ 232 (by decide) (by decide)).trans targetBase
    · exact (keep _ (by decide) (by decide) (by decide) (by decide)).trans ports.neg
    · exact pivotBase
    all_goals apply (keep _ (by decide) (by decide) (by decide) (by decide)).trans
    all_goals first | exact ports.out | exact ports.tmp | exact ports.modulus | exact ports.width
                    | exact ports.stride | exact ports.length_ | exact ports.z | exact ports.one
                    | exact ports.seed

end ANTLocal.Ch15.SEDLElim
