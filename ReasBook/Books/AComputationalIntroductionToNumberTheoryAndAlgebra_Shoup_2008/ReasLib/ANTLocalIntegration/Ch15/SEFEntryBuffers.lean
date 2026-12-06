/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch15.SEFProposalState
import Mathlib.Tactic
@[expose] public section
namespace ANTLocal.Ch15.SEFEntryBuffers
open ANTLocal.IntRAM
open ANT.Ch4.AdaptiveDivision.StoreSafety
open ANT.Ch4.TwoSquaresMachine.Assembly ANT.Ch4.TwoSquaresMachine.Timing
open ANT.Ch4.ExtendedEuclid (occurs_seq)
open CRT.BinaryMerge SEFProduct
open CRT.BitRAM hiding bank
open ANT.Ch4.InverseMachine

theorem stagedTransfer_retained (P : Program) (pc src dst len B : ℕ) (p : TransferPorts) (m : Memory)
    (clear : Bool) (loc : Occurs P pc (stagedTransfer p clear))
    (sPort : 128 ≤ p.src) (dPort : 128 ≤ p.dest) (nPort : 128 ≤ p.size)
    (sh : m p.src=(src:ℤ)) (dh : m p.dest=(dst:ℤ)) (nh : m p.size=(len:ℤ))
    (sb : 259 ≤ src) (db : 259 ≤ dst) (a : src+len ≤ B) (b : dst+len ≤ B)
    (sep : dst ≤ src ∨ src+len ≤ dst) (safe : StoreBound B m) :
    ∃ out, BoundedPath P ⟨pc,m⟩ ⟨pc+9,out⟩ (4+6*len) B ∧
      (∀ i < len, out (dst+i)=if clear then 0 else m (src+i)) ∧
      (∀ i, 128 ≤ i → (i < dst ∨ dst+len ≤ i) → out i=m i) ∧
      (∀i<121,out i=m i) := by
  have shape (q : ℕ×ℕ) (hq : q ∈ transferMoves p) : q.1 < 128 ∧ 128 ≤ q.2 := by
    simp only [transferMoves,List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl|rfl|rfl
    · exact ⟨by change 121 < 128; decide,sPort⟩
    · exact ⟨by change 122 < 128; decide,dPort⟩
    · exact ⟨by change 123 < 128; decide,nPort⟩
  obtain ⟨init,copy⟩ := occurs_seq loc rfl
  obtain ⟨head,frame⟩ := snapshotCopies_run P pc 128 B (transferMoves p) m init shape safe
  let mid := snapshotMemory m (transferMoves p) m
  have a1 : mid cpFrom=(src:ℤ) := by simpa [mid,snapshotMemory,transferMoves] using sh
  have a2 : mid cpTo=(dst:ℤ) := by simpa [mid,snapshotMemory,transferMoves] using dh
  have a3 : mid cpLeft=(len:ℤ) := by simpa [mid,snapshotMemory,transferMoves] using nh
  obtain ⟨out,done,_,_,_,fields,save⟩ :=
    transfer_run P (pc+3) src dst len B mid clear copy sb db a b sep a1 a2 a3 (boundedPath_final head)
  have keep (i : ℕ) (hi : 128 ≤ i) : mid i=m i := snapshot_keep frame (fun q hq => (shape q hq).1) i hi
  have whole := boundedPath_trans head done
  refine ⟨out,?_,?_,?_,?_⟩
  · simpa only [←Nat.add_assoc,Nat.reduceAdd,transferMoves,List.length_cons,List.length_nil] using whole
  · intro i hi
    rw [fields _ hi,keep _ (by omega)]
  · intro i hi apart
    exact (save i (by change i ≠ 121; omega) (by change i ≠ 122; omega)
      (by change i ≠ 123; omega) apart).trans (keep i hi)
  · intro i hi
    have keep:mid i=m i:=by
      simp [mid,snapshotMemory,transferMoves,cpFrom,cpTo,cpLeft,Function.update_apply,
        show i≠121 by omega,show i≠122 by omega,show i≠123 by omega]
    exact (save i (by change i≠121;omega) (by change i≠122;omega)
      (by change i≠123;omega) (.inl (by omega))).trans keep

def copyInput := stagedTransfer ⟨201,195,196⟩ false
def clearLow := stagedTransfer ⟨190,190,205⟩ true
def clearHigh := stagedTransfer ⟨203,203,204⟩ true
def block := seq copyInput (seq clearLow clearHigh)

theorem ports_frame {w:ℕ} {m z:Memory} (p:Ports m w)
    (h:∀i,190 ≤ i → i<259 → z i=m i):Ports z w :=
  ⟨fun i hi=>(h _ (by omega) (by omega)).trans (p.bankPtr i hi),
    (h _ (by decide) (by decide)).trans p.width,(h _ (by decide) (by decide)).trans p.wide,
    (h _ (by decide) (by decide)).trans p.zero,(h _ (by decide) (by decide)).trans p.one,
    (h _ (by decide) (by decide)).trans p.seed⟩

theorem buffers_run (P:Program) (pc n w B:ℕ) (m:Memory)
    (loc:Occurs P pc block) (ports:Ports m w) (width:0<w) (room:binaryStop w ≤ B)
    (input:m 201=259) (tail:m 203=((bank w 5+w:ℕ):ℤ))
    (tailSize:m 204=((binaryStop w-(bank w 5+w):ℕ):ℤ)) (lowSize:m 205=((10*w:ℕ):ℤ))
    (word:NaturalWord m 259 w n) (safe:StoreBound B m):
    ∃z,BoundedPath P ⟨pc,m⟩ ⟨pc+27,z⟩ (48+180*w) B ∧
      Ports z w ∧ NaturalWord z (bank w 5) w n ∧ BinaryHeap (binaryStop w) z ∧
      (∀j,j<2→∀i,w ≤ i→i<2*w→z (bank w j+i)=0) ∧
      (∀i,128 ≤ i→(i<259 ∨ binaryStop w ≤ i)→z i=m i) ∧ (∀i<121,z i=m i):=by
  obtain ⟨copy,rest⟩:=occurs_seq (a:=copyInput) loc rfl
  obtain ⟨clear,upper⟩:=occurs_seq (a:=clearLow) rest rfl
  have g:bank w 5+w ≤ binaryStop w:=by dsimp [bank,binaryStop];omega
  have lowEq:259+10*w=bank w 5:=by rfl
  obtain ⟨a,p1,ad,af,alow⟩:=stagedTransfer_retained P pc 259 (bank w 5) w B ⟨201,195,196⟩ m false copy
    (by decide) (by decide) (by decide) input (ports.bankPtr 5 (by decide)) ports.width (by decide)
    (by dsimp [bank];omega) (by dsimp [binaryStop]at room;omega) (g.trans room)
    (.inr (by dsimp [bank];omega)) safe
  have frameA (i:ℕ) (hi:128 ≤ i) (above:i<259 ∨ bank w 5+w ≤ i):a i=m i:=af i hi (by dsimp [bank];omega)
  have pa:Ports a w:=ports_frame ports (fun i h1 h2=>frameA i (by omega) (.inl h2))
  have aw:NaturalWord a (bank w 5) w n:=word.transport (fun i hi=>by simpa using ad i hi)
  obtain ⟨b,p2,bd,bf,blow⟩:=stagedTransfer_retained P (pc+9) 259 259 (10*w) B ⟨190,190,205⟩ a true clear
    (by decide) (by decide) (by decide) (by simpa [bank]using pa.bankPtr 0 (by decide))
    (by simpa [bank]using pa.bankPtr 0 (by decide)) ((frameA _ (by decide) (.inl (by decide))).trans lowSize)
    (by decide) (by decide) (by rw [lowEq];exact (Nat.le_add_right ..).trans (g.trans room))
    (by rw [lowEq];exact (Nat.le_add_right ..).trans (g.trans room)) (.inl le_rfl) (boundedPath_final p1)
  have frameB (i:ℕ) (hi:128 ≤ i) (above:i<259 ∨ bank w 5 ≤ i):b i=a i:=bf i hi (by rw [lowEq];exact above)
  have pb:Ports b w:=ports_frame pa (fun i h1 h2=>frameB i (by omega) (.inl h2))
  have bw:NaturalWord b (bank w 5) w n:=aw.transport (fun i _=>frameB _ (by dsimp [bank];omega) (.inr (by omega)))
  have bt:b 203=((bank w 5+w:ℕ):ℤ):=(frameB _ (by decide) (.inl (by decide))).trans ((frameA _ (by decide) (.inl (by decide))).trans tail)
  have bs:b 204=((binaryStop w-(bank w 5+w):ℕ):ℤ):=(frameB _ (by decide) (.inl (by decide))).trans ((frameA _ (by decide) (.inl (by decide))).trans tailSize)
  obtain ⟨z,p3,zd,zf,zlow⟩:=stagedTransfer_retained P (pc+18) (bank w 5+w) (bank w 5+w) (binaryStop w-(bank w 5+w)) B
    ⟨203,203,204⟩ b true upper (by decide) (by decide) (by decide) bt bt bs
    (by dsimp [bank];omega) (by dsimp [bank];omega) (by omega) (by omega) (.inl le_rfl) (boundedPath_final p2)
  have frameZ (i:ℕ) (hi:128 ≤ i) (above:i<bank w 5+w ∨ binaryStop w ≤ i):z i=b i:=zf i hi (by omega)
  have zw:NaturalWord z (bank w 5) w n:=bw.transport (fun i hi=>frameZ _ (by dsimp [bank];omega) (.inl (by omega)))
  have zeroLow (i:ℕ) (lo:259 ≤ i) (hi:i<bank w 5):z i=0:=by
    rw [frameZ i (by omega) (.inl (by omega))]
    have h:=bd (i-259) (by dsimp [bank]at hi;omega)
    simpa only [Nat.add_sub_of_le lo,↓reduceIte]using h
  have zeroHigh (i:ℕ) (lo:bank w 5+w ≤ i) (hi:i<binaryStop w):z i=0:=by
    have h:=zd (i-(bank w 5+w)) (by omega)
    simpa only [Nat.add_sub_of_le lo,↓reduceIte]using h
  refine ⟨z,?_,ports_frame pb (fun i h1 h2=>frameZ i (by omega) (.inl (by dsimp [bank];omega))),zw,?_,?_,?_,fun i hi=>(zlow i hi).trans ((blow i hi).trans (alow i hi))⟩
  · have path:=boundedPath_trans p1 (boundedPath_trans p2 p3)
    apply boundedPath_mono path
    dsimp [binaryStop,bank];omega
  · intro i lo hi
    by_cases lower:i<bank w 5
    · rw [zeroLow i lo lower];simp
    by_cases middle:i<bank w 5+w
    · have h:=zw.binary (i-bank w 5) (by omega)
      rw [Nat.add_sub_of_le (by omega)]at h
      rcases h with h|h <;>rw [h] <;>decide
    · rw [zeroHigh i (by omega) hi];simp
  · intro j hj i wi hi
    apply zeroLow (bank w j+i) (by dsimp [bank];omega)
    interval_cases j <;>dsimp [bank] <;>omega
  · intro i hi outside
    exact (frameZ i hi (by dsimp [bank,binaryStop]at outside ⊢;omega)).trans
      ((frameB i hi (by dsimp [bank,binaryStop]at outside ⊢;omega)).trans
       (frameA i hi (by dsimp [bank,binaryStop]at outside ⊢;omega)))
end ANTLocal.Ch15.SEFEntryBuffers
end
