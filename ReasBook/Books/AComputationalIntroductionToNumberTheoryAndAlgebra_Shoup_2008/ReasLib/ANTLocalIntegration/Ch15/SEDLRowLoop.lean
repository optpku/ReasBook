/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch15.SEDLCellWrite
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch15.SEDLCellPorts
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch21.AKSMachine.CyclicLoop
import Mathlib.Tactic
@[expose] public section
namespace ANTLocal.Ch15.SEDLElim
open ANTLocal.IntRAM AKS.IntProgram AKS.IntProgram.Cyclic
open ANT.Ch4.TwoSquaresMachine.Assembly hiding reg jump
open ANT.Ch4.TwoSquaresMachine.Timing ANT.Ch4.AdaptiveDivision.StoreSafety
open ANT.Ch4.InverseMachine (boundedPath_final)
open CRT.BitRAM

def singleColumn (pc:ℕ):Program :=cellPorts++cellTape (pc+5)
def rowBody : Block :=⟨299,fun pc=>(singleColumn pc).map .deterministic⟩
def rowProgram : Block := forBlock 235 234 rowBody
def rowTicks (cols w:ℕ) := cols*((5+cellTicks w)+3)+2
abbrev colAddr (a w i:ℕ):ℕ:=a+i*(2*w)
abbrev RowKeep (j:ℕ):Prop:=181< j ∧ j≠201 ∧ j≠219 ∧ j≠229 ∧ j≠235
abbrev Remains (j row count out tmp w:ℕ):Prop:=
  Outside j row (count*(2*w)) ∧ Outside j out (2*w) ∧ Outside j tmp (2*w)
def RowFrame (m z:Memory) (row count out tmp w:ℕ):Prop:=
  ∀j,RowKeep j→Remains j row count out tmp w→z j=m j

structure RowGeometry (ap row an pr out tmp mod w L stop B cols : ℕ) : Prop where
  atCol : ∀i<cols, CellGeometry ap (colAddr row w i) an (colAddr pr w i) out tmp mod w L stop B
  high : 259≤row ∧ 259≤pr ∧ 259≤ap ∧ 259≤an ∧ 259≤out ∧ 259≤tmp ∧ 259≤mod
  cap : cols≤B ∧ row+cols*(2*w)≤B ∧ pr+cols*(2*w)≤B
  scalar : ∀j<w, Remains (ap+j) row cols out tmp w ∧ Remains (an+j) row cols out tmp w ∧ Remains (mod+j) row cols out tmp w
  pivot : ∀i<cols,∀j<2*w,Remains (colAddr pr w i+j) row cols out tmp w
  inRow : ∀i<cols,∀j<2*w,Outside (colAddr row w i+j) out (2*w) ∧ Outside (colAddr row w i+j) tmp (2*w)

structure RowRegs (m:Memory) (ap row an pr out tmp mod w cols:ℕ) : Prop where
  p : m 230=(ap:ℤ)
  x : m 232=(row:ℤ)
  n : m 218=(an:ℤ)
  y : m 233=(pr:ℤ)
  o : m 182=(out:ℤ)
  t : m 183=(tmp:ℤ)
  d : m 184=(mod:ℤ)
  wv : m 185=(w:ℤ)
  stride : m 186=((2*w:ℕ):ℤ)
  count : m 234=(cols:ℤ)
  zeroV : m regZero=0
  oneV : m regOne=1
  seed : m regSeed=260

private theorem regs_transport {m z:Memory} {ap row an pr out tmp mod w cols:ℕ}
    (regs:RowRegs m ap row an pr out tmp mod w cols) (same:∀j,RowKeep j→j<259→ z j=m j):
    RowRegs z ap row an pr out tmp mod w cols := by
  constructor
  all_goals apply (same _ (by decide) (by decide)).trans
  all_goals first|exact regs.p|exact regs.x|exact regs.n|exact regs.y|exact regs.o|exact regs.t|exact regs.d|exact regs.wv|exact regs.stride|exact regs.count|exact regs.zeroV|exact regs.oneV|exact regs.seed

private theorem low_remains {row cols out tmp w j:ℕ} (high:259≤row ∧ 259≤out ∧ 259≤tmp)
    (lo:j<259):Remains j row cols out tmp w:=
  ⟨Or.inl (by omega),Or.inl (by omega),Or.inl (by omega)⟩

private theorem row_outside {i j k a w:ℕ} (len:j<2*w) (apart:k≠i) :
    Outside (colAddr a w k+j) (colAddr a w i) (2*w) := by
  rcases Nat.lt_or_gt_of_ne apart with h|h
  · have shift:=Nat.mul_le_mul_right (2*w) (show k+1 ≤ i by omega)
    rw [Nat.succ_mul] at shift
    exact Or.inl (by unfold colAddr;omega)
  · have shift:=Nat.mul_le_mul_right (2*w) (show i+1≤k by omega)
    rw [Nat.succ_mul] at shift
    exact Or.inr (by unfold colAddr;omega)

private theorem row_inside {i k a w j:ℕ} (lim:i<k)
    (away:Outside j a (k*(2*w))) : Outside j (colAddr a w i) (2*w) := by
  have shift:=Nat.mul_le_mul_right (2*w) (show i+1≤k by omega)
  rw [Nat.succ_mul] at shift
  rcases away with h|h <;> unfold Outside colAddr <;> omega

private theorem body_decode (pc:ℕ):
    RandomIntRAM.deterministicCode (rowBody.emit pc)=singleColumn pc := by
  simp [rowBody,RandomIntRAM.deterministicCode,List.map_map,Function.comp_def]

set_option maxRecDepth 14000 in
set_option maxHeartbeats 1200000 in
private theorem body_sized (pc:ℕ): (RandomIntRAM.deterministicCode (rowBody.emit pc)).length=rowBody.length := by
  rw [body_decode]
  change (cellPorts ++ cellTape (pc+5)).length=299
  rw [List.length_append]
  have h:(cellTape (pc+5)).length=294:=by
    unfold cellTape updateWord
    simp only [List.length_append,RandomIntRAM.deterministicCode,List.length_map]
    rfl
  rw [h]
  rfl

set_option maxRecDepth 14000 in
set_option maxHeartbeats 1500000 in
/-- Execute all cell updates on the selected physical row, including its
two sampled-exponent columns. The pivot row and negative pivot-column
scalar remain available for every iteration. -/
theorem row_run {P:Program} {pc q ap row an pr out tmp mod w L stop B cols:ℕ} [Fact q.Prime]
    {m:Memory} {p a:ZMod q} {x y:ℕ→ZMod q}
    (loc:Occurs P pc rowProgram) (geo:RowGeometry ap row an pr out tmp mod w L stop B cols)
    (regs:RowRegs m ap row an pr out tmp mod w cols)
    (pp:NaturalWord m ap w p.val) (nn:NaturalWord m an w (-a).val) (modulus:NaturalWord m mod w q)
    (xx:∀i<cols,NaturalWord m (colAddr row w i) (2*w) (x i).val)
    (yy:∀i<cols,NaturalWord m (colAddr pr w i) (2*w) (y i).val)
    (fit:2*q≤2^w) (heap:BinaryHeap stop m) (safe:StoreBound B m) :
    ∃z,BoundedPath P ⟨pc,m⟩ ⟨pc+303,z⟩ (rowTicks cols w) B ∧
      (∀i<cols,NaturalWord z (colAddr row w i) (2*w) (p*x i-a*y i).val) ∧
      BinaryHeap stop z ∧ RowFrame m z row cols out tmp w := by
  let I (i:ℕ) (z:Memory):Prop :=
    z 235=(i:ℤ) ∧ BinaryHeap stop z ∧ RowFrame m z row cols out tmp w ∧
    ∀k<cols,NaturalWord z (colAddr row w k) (2*w) (if k < i then (p*x k-a*y k).val else (x k).val)
  have hi:=geo.high
  have roots:259≤row ∧ 259≤out ∧ 259≤tmp:=by exact ⟨hi.1,hi.2.2.2.2.1,hi.2.2.2.2.2.1⟩
  have init:I 0 (Function.update m 235 0):=by
    refine ⟨Function.update_self ..,?_,fun j keep _=>Function.update_of_ne keep.2.2.2.2 _ _,?_⟩
    · intro j ll cap;rw [Function.update_of_ne (show j≠235 by omega)];exact heap j ll cap
    · intro k hk
      simp only [Nat.not_lt_zero,if_false]
      exact (xx k hk).transport (fun t _=>Function.update_of_ne (by unfold colAddr;omega) _ _)
  have lim (i:ℕ) (z:Memory) (inv:I i z) : z 234=(cols:ℤ):=
    (inv.2.2.1 _ (by decide) (low_remains roots (by decide))).trans regs.count
  have sites:=for_sites loc (body_sized _)
  have body : Placed P (pc+2) (singleColumn (pc+2)) :=by
    intro j hj
    have size:=body_sized (pc+2)
    rw [body_decode] at size
    have eq:=sites.bodyAt ⟨j,by simpa [←size] using hj⟩
    simpa only [body_decode] using eq
  obtain ⟨ph,ch⟩:=placed_append (xs:=cellPorts) body
  have iter (i:ℕ) (iok:i<cols) (z:Memory) (I0:I i z) (safeZ:StoreBound B z) :
    ∃v,BoundedPath P ⟨pc+2,z⟩ ⟨pc+rowBody.length+2,v⟩ (5+cellTicks w) B ∧
      v 235=(i:ℤ) ∧ I (i+1) (Function.update v 235 ((i+1:ℕ):ℤ)) := by
    obtain ⟨idx,hp,frame,data⟩:=I0
    have cfg:=regs_transport regs (fun j hk small=>frame _ hk (low_remains roots small))
    have limit:=Nat.mul_le_mul_right (2*w) iok.le
    have room:row+i*(2*w)≤B ∧ pr+i*(2*w)≤B:=by have :=geo.cap;omega
    obtain ⟨s,rHead,ports,hs⟩:=cell_ports_run ph idx cfg.stride cfg.x cfg.y cfg.p room safeZ
    have hpS:BinaryHeap stop s:=by intro j low cap;rw [hs j (by unfold PortsFrame;omega)];exact hp j low cap
    have sregs:=regs_transport cfg (fun j h _=>hs j (by unfold PortsFrame;unfold RowKeep at h;omega))
    have c:CoefficientControls s ap (colAddr row w i) out tmp mod w :=
      ⟨ports.p,ports.x,sregs.o,sregs.t,sregs.d,sregs.wv,sregs.stride,sregs.zeroV,sregs.oneV,sregs.seed⟩
    have highS (j:ℕ) (low:259≤j):s j=z j:=hs _ (by unfold PortsFrame;omega)
    have copyWord {b k num:ℕ} (word:NaturalWord m b k num) (low:259≤b) (kept:∀j<k,Remains (b+j) row cols out tmp w):
        NaturalWord s b k num := word.transport (fun j hj=>(highS _ (by omega)).trans
          (frame _ (by unfold RowKeep;omega) (kept j hj)))
    have X:NaturalWord s (colAddr row w i) (2*w) (x i).val:=by
      have live:=data i iok
      simp only [lt_irrefl,if_false] at live
      exact live.transport (fun j _=>highS _ (by unfold colAddr;omega))
    obtain ⟨v,rCell,new,hv,cf⟩:=write_cell P (pc+7) q ap (colAddr row w i) an (colAddr pr w i)
      out tmp mod w L stop B p (x i) a (y i) s ch (geo.atCol i iok) c sregs.n ports.y ports.again
      (copyWord pp (by omega) (fun j hj=>(geo.scalar j hj).1)) X
      (copyWord nn (by omega) (fun j hj=>(geo.scalar j hj).2.1))
      (copyWord (yy i iok) (by unfold colAddr;omega) (geo.pivot i iok))
      (copyWord modulus (by omega) (fun j hj=>(geo.scalar j hj).2.2)) fit hpS (boundedPath_final rHead)
    have active:259≤colAddr row w i:=by unfold colAddr;omega
    have stepFrame (j:ℕ) (keep:RowKeep j) (away:Remains j row cols out tmp w) : v j=z j:=
      (cf j keep.1 (row_inside iok away.1) away.2.1 away.2.2).trans (hs j (by unfold PortsFrame;unfold RowKeep at keep;omega))
    have regI:v 235=(i:ℤ):=((cf _ (by decide) (.inl (by omega)) (.inl (by omega))
      (.inl (by omega))).trans (hs _ (by decide))).trans idx
    refine ⟨v,boundedPath_trans rHead rCell,regI,Function.update_self ..,?_,?_,?_⟩
    · intro j low cap;rw [Function.update_of_ne (show j≠235 by omega)];exact hv j low cap
    · intro j keep away
      exact (Function.update_of_ne keep.2.2.2.2 _ _).trans ((stepFrame j keep away).trans (frame j keep away))
    · intro k hk
      by_cases same:k=i
      · subst k
        simp only [Nat.lt_succ_self,if_true]
        exact new.transport (fun j _=>Function.update_of_ne (by omega) _ _)
      · have cmp:(k < i+1)↔(k < i):=by omega
        simp only [cmp]
        apply (data k hk).transport
        intro j hj
        have base:259≤colAddr row w k+j:=by unfold colAddr;omega
        have rems:=geo.inRow k hk j hj
        exact (Function.update_of_ne (by omega) _ _).trans
          ((cf _ (by omega) (row_outside hj same) rems.1 rems.2).trans (highS _ base))
  obtain ⟨z,path,final⟩:=for_run sites I geo.cap.1 init (fun _ _ h=>h.1) lim iter safe
  refine ⟨z,path,fun i hi=>?_,final.2.1,final.2.2.1⟩
  simpa only [if_pos hi] using final.2.2.2 i hi
end ANTLocal.Ch15.SEDLElim
