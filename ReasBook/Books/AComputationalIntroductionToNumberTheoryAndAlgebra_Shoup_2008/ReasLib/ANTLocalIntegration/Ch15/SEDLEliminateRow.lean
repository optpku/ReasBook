/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch15.SEDLRowNegative
import Mathlib.Tactic
@[expose] public section
namespace ANTLocal.Ch15.SEDLElim
open ANTLocal.IntRAM AKS.IntProgram AKS.IntProgram.Cyclic
open ANT.Ch4.TwoSquaresMachine.Assembly hiding reg jump
open ANT.Ch4.TwoSquaresMachine.Timing ANT.Ch4.AdaptiveDivision.StoreSafety
open ANT.Ch4.InverseMachine (boundedPath_final)
open CRT.BitRAM

def elimRow (pc:ℕ):Program:=negCall pc ++ RandomIntRAM.deterministicCode (rowProgram.emit (pc+150))
def elimRowTicks (d w:ℕ):=negTicks w+rowTicks d w

private theorem occurs_of_placed {P : Program} {pc : ℕ} (b : Block)
    (size : (RandomIntRAM.deterministicCode (b.emit pc)).length = b.length)
    (placed : Placed P pc (RandomIntRAM.deterministicCode (b.emit pc))) :
    Occurs P pc b := by
  intro i
  apply placed i.val
  rw [size]
  exact i.isLt

set_option maxRecDepth 14000 in
private theorem mulTape_length (pc:ℕ) : (mulTape pc).length=146 := by
  simp only [mulTape,List.length_append,RandomIntRAM.deterministicCode,List.length_map]
  rfl

set_option maxRecDepth 14000 in
private theorem negCall_length (pc:ℕ) : (negCall pc).length=150 := by
  simp only [negCall,List.length_append,mulTape_length,List.length_cons,List.length_nil]
  rfl

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 14000 in
private theorem elim_cellTape_length (pc : ℕ) : (cellTape pc).length = 294 := by
  unfold cellTape updateWord
  simp only [List.length_append,RandomIntRAM.deterministicCode,List.length_map]
  rfl

private theorem elim_singleColumn_length (pc : ℕ) : (singleColumn pc).length = 299 := by
  change (cellPorts ++ cellTape (pc+5)).length = 299
  rw [List.length_append,elim_cellTape_length]
  rfl

private theorem row_body_emit_length (pc : ℕ) : (rowBody.emit pc).length = 299 := by
  simp only [rowBody,List.length_map]
  exact elim_singleColumn_length pc

set_option maxRecDepth 14000 in
private theorem row_program_emit_length (pc : ℕ) : (rowProgram.emit pc).length = 303 := by
  simp [rowProgram,forBlock,up,loopUntil,put,bump,ar,blocks,seq,empty,op,
    row_body_emit_length]

private theorem row_program_length (pc : ℕ) :
    (RandomIntRAM.deterministicCode (rowProgram.emit pc)).length = rowProgram.length := by
  change (RandomIntRAM.deterministicCode (rowProgram.emit pc)).length = 303
  simpa only [RandomIntRAM.deterministicCode,List.length_map] using row_program_emit_length pc

theorem elimRow_length (pc : ℕ) : (elimRow pc).length = 453 := by
  rw [elimRow,List.length_append,negCall_length,row_program_length]
  rfl

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 14000 in
theorem elim_row_run {P:Program} {pc q w B cols row pr c:ℕ} [Fact q.Prime]
    {m:Memory} {x y:ℕ→ZMod q} (site:Placed P pc (elimRow pc))
    (wp:1≤w) (cap:stopAt w≤B) (col:c<cols) (high:stopAt w≤row ∧ stopAt w≤pr)
    (rooms:row+cols*(2*w)≤B ∧ pr+cols*(2*w)≤B ∧ cols≤B)
    (apart:row+cols*(2*w)≤pr ∨ pr+cols*(2*w)≤row)
    (regs:RowRegs m (colAddr pr w c) row (bank w 12) pr (bank w 14) (bank w 16) (bank w 4) w cols)
    (neg:m 193=(bank w 10:ℤ)) (arg:m 215=(colAddr row w c:ℤ)) (nPtr:m 192=(bank w 12:ℤ))
    (out:m 195=(bank w 14:ℤ)) (minus:NaturalWord m (bank w 10) w (-1:ZMod q).val)
    (dv:NaturalWord m (bank w 4) w q)
    (xx:∀i<cols,NaturalWord m (colAddr row w i) (2*w) (x i).val)
    (yy:∀i<cols,NaturalWord m (colAddr pr w i) (2*w) (y i).val)
    (fit:2*q≤2^w) (hp:BinaryHeap (stopAt w) m) (safe:StoreBound B m):
    ∃z,BoundedPath P ⟨pc,m⟩ ⟨pc+453,z⟩ (elimRowTicks cols w) B ∧
      (∀i<cols,NaturalWord z (colAddr row w i) (2*w) (y c*x i-x c*y i).val) ∧
      BinaryHeap (stopAt w) z ∧
      ∀j,RowKeep j→Remains j row cols (bank w 14) (bank w 16) w →
        Outside j (bank w 12) (2*w) → z j=m j := by
  have len:(negCall pc).length=150:=negCall_length pc
  have split : Placed P pc (negCall pc) ∧
      Placed P (pc+(negCall pc).length)
        (RandomIntRAM.deterministicCode (rowProgram.emit (pc+150))) := by
    unfold elimRow at site
    exact placed_append (xs:=negCall pc) site
  obtain ⟨first,tail⟩:=split
  have counter : pc+(negCall pc).length=pc+150 :=
    congrArg (fun n:ℕ => pc+n) len
  have placedCounter :
      Placed P (pc+(negCall pc).length)
          (RandomIntRAM.deterministicCode (rowProgram.emit (pc+150))) =
        Placed P (pc+150)
          (RandomIntRAM.deterministicCode (rowProgram.emit (pc+150))) :=
    congrArg
      (fun start:ℕ =>
        Placed P start (RandomIntRAM.deterministicCode (rowProgram.emit (pc+150))))
      counter
  have rest : Placed P (pc+150)
      (RandomIntRAM.deterministicCode (rowProgram.emit (pc+150))) :=
    Eq.mp placedCounter tail
  have rowSite : Occurs P (pc+150) rowProgram :=
    occurs_of_placed rowProgram (row_program_length (pc+150)) rest
  have loRow (i:ℕ):stopAt w≤colAddr row w i:=high.1.trans (Nat.le_add_right ..)
  have loP (i:ℕ):stopAt w≤colAddr pr w i:=high.2.trans (Nat.le_add_right ..)
  have endR:=Nat.mul_le_mul_right (2*w) (show c+1≤cols by omega)
  rw [Nat.succ_mul c] at endR
  have er:colAddr row w c+2*w≤B:=by unfold colAddr;omega
  obtain ⟨s,work,minusA,heap,nf⟩:=row_negative (x c) first wp (loRow c) er neg arg nPtr out regs.o
    regs.t regs.d regs.wv regs.stride regs.zeroV regs.oneV regs.seed (xx c col) minus dv fit hp safe
  have lows(j:ℕ)(hj:181<j)(small:j<259): s j=m j:=nf j hj (.inl (by unfold bank;omega)) (.inl (by unfold bank;omega))
  have cfg:RowRegs s (colAddr pr w c) row (bank w 12) pr (bank w 14) (bank w 16) (bank w 4) w cols:=by
    constructor
    all_goals apply (lows _ (by decide) (by decide)).trans
    all_goals first|exact regs.p|exact regs.x|exact regs.n|exact regs.y|exact regs.o|exact regs.t|exact regs.d|exact regs.wv|exact regs.stride|exact regs.count|exact regs.zeroV|exact regs.oneV|exact regs.seed
  have upper(j:ℕ)(hj:stopAt w≤j):s j=m j:=nf j (by unfold stopAt at hj;omega)
    (.inr (by unfold bank stopAt at *;omega)) (.inr (by unfold bank stopAt at *;omega))
  have left:∀i<cols,NaturalWord s (colAddr row w i) (2*w) (x i).val:=
    fun i h=>(xx i h).transport (fun j _=>upper _ ((loRow i).trans (Nat.le_add_right ..)))
  have right:∀i<cols,NaturalWord s (colAddr pr w i) (2*w) (y i).val:=
    fun i h=>(yy i h).transport (fun j _=>upper _ ((loP i).trans (Nat.le_add_right ..)))
  have narrow(z:ZMod q):z.val<2^w:=(ZMod.val_lt _).trans_le (by omega)
  have modulus:NaturalWord s (bank w 4) w q:=dv.transport (fun j hj=>nf _ (by unfold bank;omega)
    (.inl (by unfold bank;omega)) (.inl (by unfold bank;omega)))
  obtain ⟨z,ran,elts,hz,fr⟩:=row_run (P:=P) (pc:=pc+150) rowSite
    (realRowGeometry wp rfl cap col high rooms apart) cfg
    ((right c col).fit_narrow (by omega) (narrow (y c))) (minusA.fit_narrow (by omega) (narrow (-(x c))))
    modulus left right fit heap (boundedPath_final work)
  exact ⟨z,boundedPath_trans work ran,elts,hz,
    fun j keep away ns=>(fr j keep away).trans (nf j keep.1 ns away.2.2)⟩
end ANTLocal.Ch15.SEDLElim
