/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch15.SEDLSweepRows
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch15.SEDLPivotResult
import Mathlib.Tactic

/-! Run the physical pivot search and update on a column of an augmented matrix. -/
@[expose] public section
namespace ANTLocal.Ch15.SEDLElim
open ANTLocal.IntRAM AKS.IntProgram AKS.IntProgram.Cyclic
open ANT.Ch4.AdaptiveDivision.StoreSafety CRT.BitRAM
open ANT.Ch4.InverseMachine (boundedPath_final registerWrite_path)
open Control

structure MatrixState {q n d : ℕ} [Fact q.Prime] (m : Memory) (w tab flags c : ℕ)
    (s : Rows (ZMod q) n d) (u v : Fin n → ZMod q) : Prop where
  table : Stored m w n (d+2) tab flags (payload s u v) s.free
  constants : Constants (q := q) m w
  ports : ProgramPorts m w n (d+2) tab flags
  col : m 228=(c : ℤ)

/-- Persistent ABI registers for the augmented matrix program. -/
def portIds : List ℕ := [237,238,220,234,194,192,193,195,218,182,183,184,185,186,240,241,242]

theorem MatrixState.frame {q n d w tab flags c c' B : ℕ} [Fact q.Prime]
    {s : Rows (ZMod q) n d} {u v : Fin n → ZMod q} {m z : Memory}
    (L : TableLayout w n (d+2) tab flags B) (st : MatrixState m w tab flags c s u v)
    (col : z 228 = (c' : ℤ)) (keep : ∀ j ∈ portIds, z j=m j)
    (high : ∀ j, 259≤j → z j=m j) : MatrixState z w tab flags c' s u v := by
  have word {b k x : ℕ} (hb : 259 ≤ b) (data : NaturalWord m b k x) : NaturalWord z b k x :=
    data.transport (fun j _ => high _ (by omega))
  refine ⟨⟨?_,?_⟩,⟨?_,?_,?_,?_⟩,?_,col⟩
  · exact fun i j hj => word (by have top := entry_high L i j; unfold stopAt at top; omega) (st.table.row i j hj)
  · intro i
    have top := start_above L i
    have room := start_room L i.isLt
    unfold stopAt at top
    exact (high _ (by omega)).trans (st.table.flag i)
  · exact fun j hj lim => (high j hj) ▸ st.constants.heap j hj lim
  · exact word (by unfold bank; omega) st.constants.modulus
  · exact word (by unfold bank; omega) st.constants.negOne
  · exact word (by unfold bank; omega) st.constants.zeroWord
  · constructor
    all_goals apply (keep _ (by decide)).trans
    all_goals first | exact st.ports.table | exact st.ports.mask | exact st.ports.height | exact st.ports.length_
                    | exact st.ports.step | exact st.ports.negOut | exact st.ports.negIn | exact st.ports.outBackup
                    | exact st.ports.neg | exact st.ports.out | exact st.ports.tmp | exact st.ports.modulus
                    | exact st.ports.width | exact st.ports.stride | exact st.ports.z | exact st.ports.one | exact st.ports.seed

def scanSetup : List Cmd :=
  [times 228 186 221, Control.plus 237 221 221, cp 238 222, cp 194 223, cp 185 224,
   Control.put 225 0, ⟨227,.mul,.lit 8,.adr 185⟩, offset 227 227 260, Control.put 226 0]

def columnCode (pc : ℕ) : Program :=
  tape scanSetup ++ (Scan.scanCode (pc+9) (pc+23) (pc+494) ++
    ([assign (reg 225) 203] ++ clearPivotCode (pc+24)))

private def rawVal {q n d : ℕ} (s : Rows (ZMod q) n d) (c : Fin d) (i : ℕ) : ℕ :=
  if h : i<n then (s.value ⟨i,h⟩ c).val else 0

private def active {q n d : ℕ} (s : Rows (ZMod q) n d) (i : ℕ) : Bool :=
  if h : i<n then decide ((⟨i,h⟩ : Fin n) ∈ s.free) else false

private theorem setup_run {P : Program} {pc q w B n d tab flags : ℕ} [Fact q.Prime]
    (s : Rows (ZMod q) n d) (u v : Fin n → ZMod q) (c : Fin d) (m : Memory)
    (loc : Placed P pc (tape scanSetup)) (L : TableLayout w n (d+2) tab flags B)
    (fit : 2*q≤2^w) (scanRoom : tab+c.val*(2*w)+n*((d+2)*(2*w))+w≤B)
    (st : MatrixState m w tab flags c s u v) (safe : StoreBound B m) :
    ∃ z, BoundedPath P ⟨pc,m⟩ ⟨pc+9,z⟩ 9 B ∧ MatrixState z w tab flags c s u v ∧
      Scan.Data z n (tab+c.val*(2*w)) ((d+2)*(2*w)) flags (bank w 8) w (rawVal s c) (active s) ∧
      Scan.At z 0 (tab+c.val*(2*w)) ((d+2)*(2*w)) flags ∧ z 226=0 := by
  let z := eval scanSetup m
  have cursorRoom : c.val*(2*w)≤B ∧ tab+c.val*(2*w)≤B := by omega
  have roomFlags := L.endFlags
  have strideBound := safe 194
  rw [st.ports.step,Int.natAbs_natCast] at strideBound
  have top := L.low
  unfold stopAt at top
  have eight : 8*w≤B ∧ 260+8*w≤B ∧ w≤B ∧ flags≤B := by omega
  have raw : ((((c.val*(2*w) : ℕ) : ℤ)).natAbs≤B) ∧
      (((tab+c.val*(2*w) : ℕ) : ℤ)).natAbs≤B ∧ (((8*w : ℕ) : ℤ)).natAbs≤B ∧
      (((8*w+260 : ℕ) : ℤ)).natAbs≤B := by
    simp only [Int.natAbs_natCast]
    omega
  push_cast at raw
  have bounded : Fits B scanSetup m := by
    simp [scanSetup,Fits,Cmd.apply,Cmd.value,Control.plus,times,cp,Control.put,offset,Op.apply,Arg.read,
      st.ports.stride,st.ports.table,st.ports.mask,st.ports.step,st.ports.width,st.col]
    exact ⟨raw.1,raw.2.1,eight.2.2.2,strideBound,eight.2.2.1,raw.2.2.1,raw.2.2.2⟩
  have keep (j : ℕ) (h : j ∉ [221,222,223,224,225,226,227]) : z j=m j := by
    apply Control.frame
    intro cmd mem
    simp only [scanSetup,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp_all [Control.plus,times,cp,Control.put,offset]
  have post := st.frame L ((keep 228 (by decide)).trans st.col)
    (fun j hj => keep j (by simp [portIds] at hj; simp; omega))
    (fun j hj => keep j (by simp; omega))
  have coords :
      z 221 = ((tab+c.val*(2*w) : ℕ) : ℤ) ∧ z 222=(flags : ℤ) ∧ z 223=(((d+2)*(2*w) : ℕ) : ℤ) ∧
      z 224=(w : ℤ) ∧ z 225=0 ∧ z 226=0 ∧ z 227=(bank w 8 : ℤ) := by
    simp [z,scanSetup,eval,Cmd.apply,Cmd.value,Control.plus,times,cp,Control.put,offset,Op.apply,Arg.read,
      st.ports.stride,st.ports.table,st.ports.mask,st.ports.step,st.ports.width,st.col,bank,add_comm]
  obtain ⟨ptr,mask,stride,width,zero,idx,null⟩ := coords
  refine ⟨z,execute P pc B m scanSetup loc bounded safe,post,
    ⟨post.ports.height,width,stride,null,post.constants.zeroWord,?_,?_⟩,⟨zero,?_,?_⟩,idx⟩
  · intro i hi
    let x : Fin n := ⟨i,hi⟩
    have wmem := post.table.row x c.val (by have := c.isLt; omega)
    have val : payload s u v x c.val = s.value x c := by simp [payload,c.isLt]
    rw [val] at wmem
    have addr : entry tab w (d+2) x c = tab+c.val*(2*w)+i*((d+2)*(2*w)) := by
      unfold entry rowBase colAddr; dsimp [x]; omega
    rw [addr] at wmem
    simpa [rawVal,hi,x] using wmem.fit_narrow (by omega : w≤2*w)
      ((ZMod.val_lt _).trans_le (by omega : q≤2^w))
  · intro i hi
    simpa [active,hi] using post.table.flag ⟨i,hi⟩
  · simpa using ptr
  · simpa using mask

def columnTicks (n d w : ℕ) : ℕ := 15 + n*(7*w+8) + n*(14+elimRowTicks (d+2) w)

set_option maxRecDepth 10000 in
theorem columnCode_length (pc : ℕ) : (columnCode pc).length=494 := by
  simp only [columnCode,clearPivotCode,sweepCode,indexedElim,List.length_append,elimRow_length]
  rfl

/-- A single actual block selects the least still-active row with nonzero
coefficient. If the search is exhausted it returns without changing the
matrix. If it finds a pivot it clears that column in the other active
rows and retires the selected pivot. -/
theorem column_run {P : Program} {pc q w B n d tab flags : ℕ} [Fact q.Prime]
    (s : Rows (ZMod q) n d) (u v : Fin n → ZMod q) (c : Fin d) (m : Memory)
    (loc : Placed P pc (columnCode pc)) (L : TableLayout w n (d+2) tab flags B)
    (fit : 2*q≤2^w) (scanRoom : tab+c.val*(2*w)+n*((d+2)*(2*w))+w≤B)
    (st : MatrixState m w tab flags c s u v) (safe : StoreBound B m) :
    ∃ z, BoundedPath P ⟨pc,m⟩ ⟨pc+494,z⟩ (columnTicks n d w) B ∧
      MatrixState z w tab flags c (step s c) u v := by
  have parts := placed_append (xs:=tape scanSetup) loc
  have scanPart := parts.2
  rw [show (tape scanSetup).length = 9 by rfl] at scanPart
  have scanLoc := placed_append (xs:=Scan.scanCode (pc+9) (pc+23) (pc+494)) scanPart
  have found := scanLoc.2
  rw [show (Scan.scanCode (pc+9) (pc+23) (pc+494)).length=14 by rfl, Nat.add_assoc] at found
  have calls := placed_append (xs:=[assign (reg 225) 203]) found
  have clearAt : Placed P (pc+24) (clearPivotCode (pc+24)) := calls.2
  obtain ⟨z,init,prepared,data,where_,idx⟩ := setup_run s u v c m parts.1 L fit scanRoom st safe
  have high0 := L.low
  have flagsHigh : 259≤flags := by
    have h := L.endRows
    unfold beyond at h
    unfold stopAt at high0
    omega
  have wordRoom : bank w 8+w≤B := by unfold bank stopAt at *; omega
  let row := Scan.findRow (fun j=>active s j && decide (rawVal s c j≠0)) 0 n
  obtain ⟨a,searched,cursor,keep⟩ := Scan.scan_run scanLoc.1
    ⟨by unfold stopAt at high0; omega, flagsHigh, by unfold bank; omega⟩
    ⟨scanRoom,L.endFlags,wordRoom⟩ 0 n (by omega) z data where_ (boundedPath_final init)
  have same := prepared.frame L ((keep _ (by decide)).trans prepared.col)
    (fun j hj => keep j (by simp [portIds] at hj; unfold Scan.Fixed; omega))
    (fun j hj => keep j (by unfold Scan.Fixed; omega))
  have pick := Scan.scan_agrees s c (rawVal s c) (active s)
    (fun i => by simp [active,i.isLt]) (fun i => by simp [rawVal,i.isLt])
  change pivot s c = if h : row<n then some ⟨row,h⟩ else none at pick
  change BoundedPath P _ ⟨if row<n then pc+23 else pc+494,a⟩ _ B at searched
  by_cases live : row<n
  · let p : Fin n := ⟨row,live⟩
    have chosen : pivot s c = some p := by simpa [live,p] using pick
    rw [if_pos live] at searched
    let b := Function.update a 203 (row : ℤ)
    have bound := L.endFlags
    have save : BoundedPath P ⟨pc+23,a⟩ ⟨pc+24,b⟩ 1 B :=
      assign_path (calls.1 0 (by decide)) (congrArg some cursor.pos) (boundedPath_final searched)
        (by change row≤B; omega)
    have fr (j : ℕ) (h : j≠203) : b j=a j := Function.update_of_ne h _ _
    have bm := same.frame L ((fr _ (by decide)).trans same.col)
      (fun j hj => fr j (by simp [portIds] at hj; omega)) (fun j hj => fr j (by omega))
    have sweepState : SweepState b w n (d+2) tab flags 0 c p (payload s u v) s.free :=
      ⟨bm.table,bm.constants,bm.ports,(fr _ (by decide)).trans ((keep _ (by decide)).trans idx),
        Function.update_self ..,bm.col⟩
    obtain ⟨last,cleared,state⟩ := clear_pivot_run s u v p c b clearAt L fit sweepState (boundedPath_final save)
    refine ⟨last,boundedPath_mono (boundedPath_trans init
      (boundedPath_trans searched (boundedPath_trans save cleared))) (by unfold columnTicks; omega),?_⟩
    simpa [step,chosen] using
      (show MatrixState last w tab flags c (clear s c p) u v from ⟨state.table,state.constants,state.ports,state.col⟩)
  · have absent : pivot s c=none := by simpa [live] using pick
    rw [if_neg live] at searched
    exact ⟨a,boundedPath_mono (boundedPath_trans init searched) (by unfold columnTicks; omega),by simpa [step,absent] using same⟩

end ANTLocal.Ch15.SEDLElim
