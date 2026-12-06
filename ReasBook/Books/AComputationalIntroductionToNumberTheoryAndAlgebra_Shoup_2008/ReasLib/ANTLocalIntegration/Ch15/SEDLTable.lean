/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch15.SEDLTableGeometry
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch15.SEDLAugment
import Mathlib.Tactic
@[expose] public section
namespace ANTLocal.Ch15.SEDLElim
open ANTLocal.IntRAM
open ANT.Ch4.AdaptiveDivision.StoreSafety
open CRT.BitRAM

/-- All mutable coefficient words are above the bounded arithmetic bank.
The binary flags are stored immediately following the final row. -/
structure TableLayout (w rows cols tab flags B:ℕ) : Prop where
  width : 1≤w
  low : stopAt w≤tab
  endRows : beyond tab w cols rows≤flags
  endFlags : flags+rows ≤ B

def entry (tab w cols i j:ℕ):ℕ := colAddr (rowBase tab w cols i) w j

theorem start_above {w nr cols tab flags B:ℕ} (L:TableLayout w nr cols tab flags B) (i:ℕ) :
    stopAt w≤rowBase tab w cols i:=L.low.trans (Nat.le_add_right ..)

theorem start_room {w nr cols tab flags B:ℕ} (L:TableLayout w nr cols tab flags B)
    {i:ℕ} (h:i<nr) : rowBase tab w cols i+cols*(2*w)≤flags := by
  have m:=Nat.mul_le_mul_right (cols*(2*w)) (show i+1≤nr by omega)
  rw [Nat.succ_mul i] at m
  have bound:=L.endRows
  unfold rowBase beyond at *
  omega

theorem rows_apart {w nr cols tab flags B:ℕ} (L:TableLayout w nr cols tab flags B)
    {i p:ℕ} (diff:i≠p) :
    rowBase tab w cols i+cols*(2*w)≤rowBase tab w cols p ∨
    rowBase tab w cols p+cols*(2*w)≤rowBase tab w cols i := by
  rcases Nat.lt_or_gt_of_ne diff with h|h
  · have e:=Nat.mul_le_mul_right (cols*(2*w)) (show i+1≤p by omega)
    rw [Nat.succ_mul i] at e
    exact Or.inl (by unfold rowBase;omega)
  · have e:=Nat.mul_le_mul_right (cols*(2*w)) (show p+1 ≤ i by omega)
    rw [Nat.succ_mul p] at e
    exact Or.inr (by unfold rowBase;omega)

theorem entry_room {w nr cols tab flags B:ℕ} (L:TableLayout w nr cols tab flags B)
    {i j:ℕ} (hi:i<nr)(hj:j<cols):entry tab w cols i j+2*w≤flags:=by
  have cap:=start_room L hi
  have l:=Nat.mul_le_mul_right (2*w) (show j+1≤cols by omega)
  rw[Nat.succ_mul j] at l
  unfold entry colAddr;omega

theorem entry_high {w nr cols tab flags B:ℕ} (L:TableLayout w nr cols tab flags B) (i j:ℕ):
    stopAt w≤entry tab w cols i j:=(start_above L i).trans (Nat.le_add_right ..)

theorem other_row {w nr cols tab flags B:ℕ} (L:TableLayout w nr cols tab flags B)
    {i p j b:ℕ} (diff:i≠p) (col:j<cols) (bit:b<2*w):
    Outside (entry tab w cols i j+b) (rowBase tab w cols p) (cols*(2*w)) := by
  have sep:=rows_apart L diff
  have l:=Nat.mul_le_mul_right (2*w) (show j+1≤cols by omega)
  rw [Nat.succ_mul j] at l
  rcases sep with h|h <;> unfold entry colAddr Outside <;> omega

structure Stored {q:ℕ} (m:Memory) (w n cols tab flags:ℕ) (A:Fin n→ℕ→ZMod q) (free:Finset (Fin n)) : Prop where
  row : ∀i:Fin n,∀ j<cols,NaturalWord m (entry tab w cols i j) (2*w) (A i j).val
  flag : ∀ i:Fin n,m (flags+i.val)=if i∈free then (1:ℤ) else 0

structure Constants {q:ℕ} [Fact q.Prime] (m:Memory) (w:ℕ) : Prop where
  heap : BinaryHeap (stopAt w) m
  modulus : NaturalWord m (bank w 4) w q
  negOne : NaturalWord m (bank w 10) w (-1:ZMod q).val
  zeroWord : NaturalWord m (bank w 8) w 0

structure ProgramPorts (m:Memory) (w nr cols tab flags:ℕ) : Prop where
  table : m 237=(tab:ℤ)
  mask : m 238=(flags:ℤ)
  height : m 220=(nr:ℤ)
  length_ : m 234=(cols:ℤ)
  step : m 194=((cols*(2*w):ℕ):ℤ)
  negOut : m 192=(bank w 12:ℤ)
  negIn : m 193=(bank w 10:ℤ)
  outBackup : m 195=(bank w 14:ℤ)
  neg : m 218=(bank w 12:ℤ)
  out : m 182=(bank w 14:ℤ)
  tmp : m 183=(bank w 16:ℤ)
  modulus : m 184=(bank w 4:ℤ)
  width : m 185=(w:ℤ)
  stride : m 186=((2*w:ℕ):ℤ)
  z : m regZero=0
  one : m regOne=1
  seed : m regSeed=260

/-- Registers changed by one complete row sweep except the external
column index, the chosen pivot and all persistent table ports. -/
abbrev InnerKeep (j:ℕ):Prop := RowKeep j ∧ j≠209 ∧ j≠215 ∧ j≠232 ∧ j≠226

theorem ports_transport {m z:Memory} {w nr cols tab flags:ℕ}
    (p:ProgramPorts m w nr cols tab flags)
    (f:∀ j,InnerKeep j→j<259→z j=m j): ProgramPorts z w nr cols tab flags := by
  constructor
  all_goals apply (f _ (by decide) (by decide)).trans
  all_goals first
    | exact p.table
    | exact p.mask
    | exact p.height
    | exact p.length_
    | exact p.step
    | exact p.negOut
    | exact p.negIn
    | exact p.outBackup
    | exact p.neg
    | exact p.out
    | exact p.tmp
    | exact p.modulus
    | exact p.width
    | exact p.stride
    | exact p.z
    | exact p.one
    | exact p.seed
end ANTLocal.Ch15.SEDLElim
