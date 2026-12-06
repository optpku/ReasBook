/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch15.SEDLPowerKernel
import Mathlib.Tactic
@[expose] public section
namespace ANTLocal.Ch15.SEDLTrialMachine
open ANTLocal.IntRAM
open ANT.Ch4.AdaptiveDivision.StoreSafety ANT.Ch4.InverseMachine ANT.Ch4.ExtendedEuclid
open ANT.Ch4.TwoSquaresMachine.Assembly ANT.Ch4.TwoSquaresMachine.Timing
open AKS.IntProgram.Cyclic CRT.BitRAM

structure AddressWord (m:Memory) (ptr size:Fin 259) (w B a l x:ℕ):Prop where
  ptrHigh : 205 ≤ ptr.val
  sizeHigh : 205 ≤ size.val
  aRead : m ptr=(a:ℤ)
  lRead : m size=(l:ℤ)
  big : 259 ≤ a
  fits : a+l ≤ B
  away : a+l ≤ work w ∨ square w+2*w ≤ a
  bits : NaturalWord m a l x

theorem AddressWord.keep {m z ptr size w B a l x} (word:AddressWord m ptr size w B a l x) (fr:keep m z w):
    AddressWord z ptr size w B a l x:=by
  have reg (r:Fin 259) (hr:205 ≤ r.val):z r=m r:=fr _ hr (Or.inl (by have:=r.isLt;dsimp [work];omega))
  exact ⟨word.ptrHigh,word.sizeHigh,(reg _ word.ptrHigh).trans word.aRead,(reg _ word.sizeHigh).trans word.lRead,
    word.big,word.fits,word.away,word.bits.transport (fun i lo=>fr _ (by have:=word.big;omega) (by
      dsimp [outside];have:=word.away;omega))⟩

theorem keep_trans {m u z:Memory} {w:ℕ} (a:keep m u w) (b:keep u z w):keep m z w:=
  fun i hi far=>(b i hi far).trans (a i hi far)

theorem keep_of_work {m z:Memory} {d n w:ℕ} (h:Stable m z d n)
    (lo:work w ≤ d) (hi:d+n ≤ square w+2*w):keep m z w:=by
  intro i li away
  apply h i (by omega)
  dsimp [outside] at away;omega

def powerTo (src wid ex len dst:ℕ):Block:=seq (paddedCopy src 229 wid 232)
  (seq (setOne 228 232) (seq (kernel ex len) (stagedTransfer ⟨228,dst,232⟩ false)))

def powerCost (w l L:ℕ):ℕ:=8+6*(l+2*w)+(5+6*(2*w))+(11+exponentCoreTicks 1 w L)+(4+6*(2*w))

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1600000 in
theorem power_to_run {P:Program} {pc n w B ab al eb L e dest:ℕ} [Fact n.Prime] {m:Memory} (x:ZMod n)
    (src wid ex len dst:Fin 259) (site:Occurs P pc (powerTo src wid ex len dst))
    (ports:PowerPorts m n w) (input:AddressWord m src wid w B ab al x.val)
    (exp:AddressWord m ex len w B eb L e) (dstHigh:205 ≤ dst.val) (dRead:m dst=(dest:ℤ))
    (dstBig:square w+2*w ≤ dest) (dstRoom:dest+2*w ≤ B)
    (inputFit:al ≤ 2*w) (expFit:L ≤ w) (hw:0<w) (room:stop w ≤ B) (fit:2*n ≤ 2^w)
    (heap:BinaryHeap (stop w) m) (safe:StoreBound B m):
    ∃z,BoundedPath P ⟨pc,m⟩ ⟨pc+401,z⟩ (powerCost w al L) B ∧ NaturalWord z dest (2*w) (x^e).val ∧
      BinaryHeap (stop w) z ∧ ∀i,205 ≤ i → outside i w → (i<dest ∨ dest+2*w ≤ i) → z i=m i:=by
  obtain ⟨copy,rest⟩:=occurs_seq (a:=paddedCopy src 229 wid 232) site rfl
  obtain ⟨unit,right⟩:=occurs_seq (a:=setOne 228 232) rest rfl
  have sized : SizedBlock (kernel ex len):=seq_sized (fun _=>rfl) exponent_core_sized
  obtain ⟨pow,save⟩:=occurs_seq (a:=kernel ex len) right (sized _)
  have landing:Occurs P (pc+392) (stagedTransfer ⟨228,dst,232⟩ false):=by
    simpa only [show (paddedCopy src 229 wid 232).length=18 from rfl,show (setOne 228 232).length=10 from rfl,
      show (kernel ex len).length=364 from rfl,Nat.add_assoc,Nat.reduceAdd] using save
  have upto (i:Fin 259) (lo:205 ≤ i.val):outside i.val w:=Or.inl (by have:=i.isLt;dsimp [work];omega)
  have inside:fixed w+2*w ≤ B:=by dsimp [fixed,stop] at *;omega
  have ps:∀ r∈[src,(229:Fin 259),wid,232],128 ≤ r.val:=by
    intro r hr
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl
    · have:=input.ptrHigh;omega
    · decide
    · have:=input.sizeHigh;omega
    · decide
  obtain ⟨u,p1,uu,fr1⟩:=padded_copy_run P pc B ab (fixed w) al (2*w) x.val src 229 wid 232 m copy ps
    input.aRead ports.base input.lRead ports.wide input.big (by dsimp [fixed];omega) input.fits inside inputFit
    (by have:=input.away;dsimp [separate,work,fixed,square] at *;omega) input.bits safe
  have k1:=keep_of_work (w:=w) fr1 (by dsimp [work,fixed];omega) (by dsimp [fixed,square];omega)
  have h1:=ports.keep k1
  obtain ⟨v,p2,vv,fr2⟩:=set_one_run P (pc+18) B (acc w) (2*w) 228 232 u unit (by decide) (by decide) h1.ac h1.wide
    (by dsimp [acc];omega) (by dsimp [acc,fixed] at *;omega) (by omega) (boundedPath_final p1)
  have k2:=keep_of_work (w:=w) fr2 (by dsimp [work,acc];omega) (by dsimp [acc,square];omega)
  have e2:=exp.keep (keep_trans k1 k2)
  have bx:NaturalWord v (fixed w) (2*w) x.val:=uu.transport (fun i _=>fr2 _ (by dsimp [fixed];omega) (Or.inr (by dsimp [acc,fixed];omega)))
  have heap2:=heap_after_naturalWord (heap_after_naturalWord heap uu fr1) vv fr2
  obtain ⟨z,p3,zz,hz,fr3⟩:=power_run (pc:=pc+28) x ex len pow e2.ptrHigh e2.sizeHigh (h1.keep k2) e2.aRead e2.lRead e2.bits
    e2.big e2.fits e2.away expFit hw room fit vv bx heap2 (boundedPath_final p2)
  have k3:=keep_trans (keep_trans k1 k2) fr3
  have h3:=ports.keep k3
  obtain ⟨out,p4,oo,fr4⟩:=stagedTransfer_run P (pc+392) (acc w) dest (2*w) B ⟨228,dst,232⟩ z false landing
    (by change 128 ≤ 228;decide) (by change 128 ≤ dst.val;omega) (by change 128 ≤ 232;decide) h3.ac ((k3 dst dstHigh (upto dst dstHigh)).trans dRead) h3.wide
    (by dsimp [acc];omega) (by dsimp [square] at *;omega) (by dsimp [acc,fixed] at *;omega) dstRoom
    (Or.inr (by dsimp [acc,square] at *;omega)) (boundedPath_final p3)
  have ans:NaturalWord out dest (2*w) (x^e).val:=⟨zz.fits,fun i hi=>(oo i hi).trans (zz.digits i hi)⟩
  exact ⟨out,boundedPath_trans (boundedPath_trans (boundedPath_trans p1 p2) p3) p4,ans,
    heap_after_naturalWord hz ans fr4,fun i li away od=>(fr4 i (by omega) od).trans (k3 i li away)⟩

end ANTLocal.Ch15.SEDLTrialMachine
