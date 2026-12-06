/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch15.SEDLRowElimination
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch21.AKSMachine.PerfectPowers
import Mathlib.Tactic
@[expose] public section
namespace ANTLocal.Ch15.SEDLElim.Scan
open ANTLocal.IntRAM AKS.IntProgram AKS.PowerRAM
open ANT.Ch4.AdaptiveDivision.StoreSafety
open ANT.Ch4.InverseMachine (boundedPath_final registerWrite_path)
open CRT.BitRAM

/-- Inspect the current row's free marker, then compare its entire
pivot-column word to zero. Advancing steps down the column by one row
stride. The physical cursor is the result on either exit. -/
def scanCode (pc found exhausted : ℕ) : Program :=
  [.branch .eq (reg 225) (reg 220) exhausted,
   .branch .eq (ind 222) (imm 0) (pc+10),
   assign (reg 224) cmpRemaining] ++
  compareCode (pc+3) 221 227 found (pc+10) found ++
  [.arithmetic .add (reg 221) (reg 223) (dst 221),
   .arithmetic .add (reg 222) (imm 1) (dst 222),
   .arithmetic .add (reg 225) (imm 1) (dst 225), jump pc]

def findRow (eligible : ℕ→Bool) (i : ℕ) : ℕ→ℕ
  | 0=>i
  | k+1=>if eligible i then i else findRow eligible (i+1) k

abbrev Fixed (j:ℕ) : Prop := j≠150 ∧ j≠151 ∧ j≠152 ∧ j≠221 ∧ j≠222 ∧ j≠225

structure Data (m:Memory) (n o stride flags nullAddr w : ℕ) (value:ℕ→ℕ) (live:ℕ→Bool) : Prop where
  stop : m 220=(n:ℤ)
  width : m 224=(w:ℤ)
  jumpBy : m 223=(stride:ℤ)
  nullPtr : m 227=(nullAddr:ℤ)
  zeroWord : NaturalWord m nullAddr w 0
  data : ∀i<n,NaturalWord m (o+i*stride) w (value i)
  flag : ∀i<n,m (flags+i) = if live i then (1:ℤ) else 0

structure At (m:Memory) (i o stride flags : ℕ) : Prop where
  pos : m 225=(i:ℤ)
  ptr : m 221=((o+i*stride:ℕ):ℤ)
  mark : m 222=((flags+i:ℕ):ℤ)

theorem Data.frame {m z:Memory} {n o stride flags nullAddr w : ℕ} {val:ℕ→ℕ} {on:ℕ→Bool}
    (r:Data m n o stride flags nullAddr w val on) (high:259≤o ∧ 259≤flags ∧ 259≤nullAddr)
    (same:∀j,Fixed j→z j=m j) : Data z n o stride flags nullAddr w val on := by
  have cells (j:ℕ) (hj:259≤j) : z j=m j:=same _ (by unfold Fixed;omega)
  refine ⟨(same _ (by decide)).trans r.stop,(same _ (by decide)).trans r.width,
    (same _ (by decide)).trans r.jumpBy,(same _ (by decide)).trans r.nullPtr,
    r.zeroWord.transport (fun i _=>cells _ (by omega)),?_,?_⟩
  · exact fun i hi=>(r.data i hi).transport (fun j _=>cells _ (by omega))
  · exact fun i hi=>(cells _ (by omega)).trans (r.flag i hi)

private theorem addBound {P:Program} {pc x y d B : ℕ} {m:Memory} {a b:Operand}
    (loc:P.getD pc .halt=.arithmetic .add a b (dst d))
    (ax:ANTLocal.IntRAM.read m a=some (x:ℤ)) (by_:ANTLocal.IntRAM.read m b=some (y:ℤ))
    (safe:StoreBound B m) (bound:x+y≤B) :
    BoundedPath P ⟨pc,m⟩ ⟨pc+1,Function.update m d ((x+y:ℕ):ℤ)⟩ 1 B :=
  registerWrite_path loc ax by_ (by simp [arithmetic]) rfl safe (by simpa only [← Nat.cast_add,Int.natAbs_natCast] using bound)

private theorem advance {P:Program} {pc found exhausted i o stride flags B : ℕ} {m:Memory}
    (loc:Placed P pc (scanCode pc found exhausted)) (atRow:At m i o stride flags)
    (st:m 223=(stride:ℤ)) (room:o+(i+1)*stride≤B ∧ flags+i+1≤B ∧ i+1≤B)
    (safe:StoreBound B m) :
    ∃z,BoundedPath P ⟨pc+10,m⟩ ⟨pc,z⟩ 4 B ∧ At z (i+1) o stride flags ∧
      ∀j, j≠221 → j≠222 → j≠225 → z j=m j := by
  let m1:=Function.update m 221 ((o+i*stride+stride:ℕ):ℤ)
  let m2:=Function.update m1 222 ((flags+i+1:ℕ):ℤ)
  let m3:=Function.update m2 225 ((i+1:ℕ):ℤ)
  have p1 : BoundedPath P ⟨pc+10,m⟩ ⟨pc+11,m1⟩ 1 B := by
    apply addBound (loc 10 (by change 10<14;decide)) (congrArg some atRow.ptr) (congrArg some st) safe
    simpa [Nat.add_mul,Nat.add_assoc] using room.1
  have p2 : BoundedPath P ⟨pc+11,m1⟩ ⟨pc+12,m2⟩ 1 B := by
    apply addBound (loc 11 (by change 11<14;decide)) (x:=flags+i) (y:=1) _ rfl (boundedPath_final p1) room.2.1
    exact congrArg some (by simpa [m1] using atRow.mark)
  have p3 : BoundedPath P ⟨pc+12,m2⟩ ⟨pc+13,m3⟩ 1 B := by
    apply addBound (loc 12 (by change 12<14;decide)) (x:=i) (y:=1) _ rfl (boundedPath_final p2) room.2.2
    exact congrArg some (by simpa [m2,m1] using atRow.pos)
  have back:=jump_path (loc 13 (by change 13<14;decide)) (boundedPath_final p3)
  refine ⟨m3,boundedPath_trans p1 (boundedPath_trans p2 (boundedPath_trans p3 back)),?_,?_⟩
  · exact ⟨by simp [m3],by simp [m3,m2,m1,Nat.add_mul,Nat.add_assoc],by simp [m3,m2,Nat.add_assoc]⟩
  · intro j h1 h2 h3
    simp [m3,m2,m1,Function.update_of_ne,h1,h2,h3]

private theorem guard {P:Program} {pc found exhausted i o stride flags nullAddr w n B : ℕ} {m:Memory}
    {val:ℕ→ℕ} {on:ℕ→Bool} (live:i<n)
    (loc:Placed P pc (scanCode pc found exhausted))
    (data:Data m n o stride flags nullAddr w val on) (atRow:At m i o stride flags)
    (high:259≤o ∧ 259≤flags ∧ 259≤nullAddr) (room:o+i*stride+w≤B ∧ nullAddr+w≤B)
    (safe:StoreBound B m) :
    ∃z, BoundedPath P ⟨pc,m⟩ ⟨if on i && decide (val i≠0) then found else pc+10,z⟩ (7*w+4) B ∧
      ∀j,j≠150 → j≠151 → j≠152 → z j=m j := by
  have go : BoundedPath P ⟨pc,m⟩ ⟨pc+1,m⟩ 1 B := by
    simpa [comparison,show (i:ℤ)≠(n:ℤ) by omega] using
      branch_path (loc 0 (by change 0<14;decide)) (congrArg some atRow.pos) (congrArg some data.stop) safe
  have branch:=branch_path (loc 1 (by change 1<14;decide)) (indirect_read atRow.mark) (rfl: ANTLocal.IntRAM.read m (imm 0)=some 0) safe
  rw [data.flag i live] at branch
  cases mark:on i with
  | false =>
    have skip:BoundedPath P ⟨pc+1,m⟩ ⟨pc+10,m⟩ 1 B:=by simpa [mark,comparison] using branch
    exact ⟨m,by simp only [Bool.false_and,Bool.false_eq_true,if_false];exact boundedPath_mono (boundedPath_trans go skip) (by omega),fun _ _ _ _=>rfl⟩
  | true =>
    have check:BoundedPath P ⟨pc+1,m⟩ ⟨pc+2,m⟩ 1 B:=by simpa [mark,comparison,Nat.add_assoc] using branch
    let h:=Function.update m cmpRemaining (w:ℤ)
    have load:BoundedPath P ⟨pc+2,m⟩ ⟨pc+3,h⟩ 1 B:=assign_path (loc 2 (by change 2<14;decide)) (congrArg some data.width) safe (by simpa using show w≤B by omega)
    have hframe (j:ℕ) (j0:j≠150):h j=m j:=Function.update_of_ne j0 _ _
    have cloc:Placed P (pc+3) (compareCode (pc+3) 221 227 found (pc+10) found) := by
      obtain ⟨pref,_⟩:=placed_append loc
      exact (placed_append pref).2
    have vw:NaturalWord h (o+i*stride) w (val i):=(data.data i live).transport (fun t _=>hframe _ (by omega))
    have zw:NaturalWord h nullAddr w 0:=data.zeroWord.transport (fun j _=>hframe _ (by omega))
    obtain ⟨z,ran,same⟩:=compare_words_run P (pc+3) 221 227 (o+i*stride) nullAddr w (val i) 0 B
      found (pc+10) found h cloc (by omega) high.2.2 room.1 room.2 (by decide) (by decide)
      ((hframe _ (by decide)).trans atRow.ptr) ((hframe _ (by decide)).trans data.nullPtr)
      (by simp [h]) vw zw (boundedPath_final load)
    refine ⟨z,?_,fun j h0 h1 h2=>(same _ h0 h1 h2).trans (hframe _ h0)⟩
    have path:=boundedPath_trans go (boundedPath_trans check (boundedPath_trans load ran))
    rw [show 1+(1+(1+(1+7*w)))=7*w+4 by omega] at path
    by_cases eq:val i=0 <;> simpa [mark,eq,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using path

/-- Complete downward scan. The exact same physical cursor serves both as
the mathematical pivot and as the row index for the following elimination
pass. No row data, free marker, or caller parameter is overwritten. -/
theorem scan_run {P:Program} {pc found exhausted o stride flags nullAddr w n B : ℕ} {val:ℕ→ℕ}
    {on:ℕ→Bool} (loc:Placed P pc (scanCode pc found exhausted))
    (high:259≤o ∧ 259≤flags ∧ 259≤nullAddr) (room:o+n*stride+w≤B ∧ flags+n≤B ∧ nullAddr+w≤B)
    (i rest:ℕ) (covers:i+rest=n) (m:Memory) (data:Data m n o stride flags nullAddr w val on)
    (now:At m i o stride flags) (safe:StoreBound B m) :
    let row:=findRow (fun j=>on j && decide (val j≠0)) i rest
    ∃z,BoundedPath P ⟨pc,m⟩ ⟨if row<n then found else exhausted,z⟩ (1+rest*(7*w+8)) B ∧
      At z row o stride flags ∧ ∀j,Fixed j→z j=m j := by
  induction rest generalizing i m with
  | zero =>
    have done_:i=n:=by omega
    have finish:BoundedPath P ⟨pc,m⟩ ⟨exhausted,m⟩ 1 B := by
      simpa [comparison,done_] using branch_path (loc 0 (by change 0<14;decide))
        (congrArg some now.pos) (congrArg some data.stop) safe
    exact ⟨m,by simpa [findRow,done_] using finish,now,fun _ _=>rfl⟩
  | succ k ih =>
    have inRange:i<n:=by omega
    have ptrB:=Nat.mul_le_mul_right stride (show i≤n by omega)
    obtain ⟨z,r,frame⟩:=guard inRange loc data now high ⟨by omega,room.2.2⟩ safe
    have rframe (j:ℕ) (h:Fixed j) : z j=m j:=frame j h.1 h.2.1 h.2.2.1
    have znow:At z i o stride flags :=
      ⟨(frame _ (by decide) (by decide) (by decide)).trans now.pos,
       (frame _ (by decide) (by decide) (by decide)).trans now.ptr,
       (frame _ (by decide) (by decide) (by decide)).trans now.mark⟩
    by_cases hit:(on i && decide (val i≠0))=true
    · simp only [hit,if_true] at r
      simp only [findRow,hit,if_true,if_pos inRange]
      exact ⟨z,boundedPath_mono r (by nlinarith),znow,rframe⟩
    · simp only [if_neg hit] at r
      have rz:=data.frame high rframe
      have ptrS:=Nat.mul_le_mul_right stride (show i+1≤n by omega)
      obtain ⟨u,step,unow,f⟩:=advance loc znow rz.jumpBy ⟨by omega,by omega,by omega⟩ (boundedPath_final r)
      have erased (j:ℕ) (h:Fixed j):u j=m j:=
        (f j h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2).trans (rframe j h)
      obtain ⟨last,past,atLast,lastFrame⟩:=ih (i+1) (by omega) u (data.frame high erased)
        unow (boundedPath_final step)
      simp only [findRow,if_neg hit]
      exact ⟨last,boundedPath_mono (boundedPath_trans r (boundedPath_trans step past))
        (by rw [Nat.succ_mul k (7*w+8)];omega),atLast,fun j h=>(lastFrame j h).trans (erased j h)⟩

end ANTLocal.Ch15.SEDLElim.Scan
