/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch15.SEDLPacketScan
import Mathlib.Tactic
@[expose] public section
namespace ANTLocal.Ch15.SEDLPacket
open ANTLocal.IntRAM AKS.IntProgram SEDLInput
open ANT.Ch4.AdaptiveDivision.StoreSafety ANT.Ch4.InverseMachine CRT.BinaryMerge
open CRT.BitRAM (NaturalWord)
open ANT.Ch4.TwoSquaresMachine.Timing (Occurs)

def packet (p q y g a : ℕ) : List ℤ := [p,q,y,g,a]
def widths (xs : List ℤ) := xs.map fun n => (binaryDigits n.natAbs).length
def packetSign (xs : List ℤ) := archive (serialize xs).length+1

def RawArchive (m : Memory) (xs : List ℤ) :=
  let l:=(serialize xs).length
  ∀j,2 ≤ j → j<l → m (archive l+j)=inputMemory xs j

def ArchivedFields (m : Memory) (base : ℕ) (xs : List ℤ) : Prop :=
  ∀ (pre rest : List ℤ) (n : ℕ), xs=pre++(n:ℤ)::rest →
    m (base+headerOffset pre)=((binaryDigits n).length:ℤ) ∧
    NaturalWord m (base+headerOffset pre+1) (binaryDigits n).length n

private theorem archive_headers {m : Memory} {base : ℕ} {xs : List ℤ} (fetch : ArchivedFields m base xs)
    (pre : List ℤ) (ns : List ℕ) (split : xs=pre++ns.map Int.ofNat) :
    HeaderChain m (base+headerOffset pre) (ns.map fun n=>(binaryDigits n).length) := by
  induction ns generalizing pre with
  | nil=>trivial
  | cons n ns ih=>
    have first:=fetch pre (ns.map Int.ofNat) n split
    refine ⟨first.1,?_⟩
    have loc : base+headerOffset (pre++[(n:ℤ)])=base+headerOffset pre+(binaryDigits n).length+2 := by
      simp [headerOffset,serializeInteger,List.flatMap_append];omega
    rw [←loc]
    apply ih
    simpa using split

def packetCapture (pc : ℕ) := RandomIntRAM.deterministicCode ((controlTape (scan 230 5)).emit pc)
def inputCapture := inputCode ++ packetCapture 20

theorem packet_input_run (P : Program) (p q y g a : ℕ) (loc : Placed P 0 inputCapture) :
    let xs:=packet p q y g a
    let l:=(serialize xs).length
    ∃ z, BoundedPath P ⟨0,inputMemory xs⟩ ⟨40,z⟩ (5*l+36) (storeCap l) ∧
      z 0=((storeCap l:ℕ):ℤ) ∧ Saved z 230 (packetSign xs) (widths xs) ∧ ArchivedFields z (archive l) xs ∧
      RawArchive z xs ∧ ∀j, storeCap l ≤ j → z j=0 := by
  let xs:=packet p q y g a
  let l:=(serialize xs).length
  let base:=archive l
  let s:=packetSign xs
  obtain ⟨boot,ports⟩:=placed_append (xs:=inputCode) loc
  obtain ⟨m,initial,pos,_,copy,outside⟩:=input_run P xs rfl boot
  have archiveData : ArchivedFields m base xs := by
    intro pre rest n eq
    apply archived_word pre rest n base
    simpa [←eq] using copy
  have chain : HeaderChain m (s+1) (widths xs) := by
    simpa [xs,packet,widths,s,packetSign,headerOffset,base,l,Nat.add_assoc] using
      (archive_headers (xs:=xs) (base:=base) archiveData [] [p,q,y,g,a] rfl)
  have cut : s+span (widths xs)=storeCap l := by
    have w := span_payload xs
    change span (widths xs)=(xs.flatMap serializeInteger).length at w
    rw [w];dsimp only [s,packetSign,storeCap,l,archive,serialize,List.length_cons];omega
  have low : 230+2*(widths xs).length≤s := by
    change 230+2*5≤8192+2048*l+1
    omega
  obtain ⟨z,tr,values,end_,frame⟩:=SEDLPacket.scan_trace (widths xs) 230 s (storeCap l) m (by decide) low cut.le pos chain
  have fetched : Occurs P 20 (controlTape (scan 230 5)) := by
    intro i;exact ports i.val (by change i.val<20;exact i.isLt)
  have walk:=controlTape_run P 20 (storeCap l) (scan 230 5) m z fetched tr (boundedPath_final initial)
  have far (j : ℕ) (hi : base≤j) : z j=m j := by
    apply frame j (by dsimp [base,archive] at hi;omega) (.inr ?_)
    change 230+2*5≤j;dsimp [base,archive] at hi;omega
  refine ⟨z,boundedPath_mono (boundedPath_trans initial walk) (by change 5*l+16+20≤5*l+36;omega),
    end_.trans (congrArg Int.ofNat cut),values,?_,fun j lo hi=>(far _ (Nat.le_add_right ..)).trans (copy j lo hi),?_⟩
  · intro pre rest n eq
    obtain ⟨hdr,word⟩:=archiveData pre rest n eq
    exact ⟨(far _ (Nat.le_add_right _ _)).trans hdr,word.transport (fun i _=>far _ (show base≤base+headerOffset pre+1+i by omega))⟩
  · intro j hj
    have big : base+l≤j := by change 8192+2049*l≤j at hj;dsimp [base,archive];omega
    have cap : l≤j := by omega
    rw [far _ (by omega),outside _ (by dsimp [base,archive] at big;omega) (.inr big)]
    simp [inputMemory,List.getD_eq_getElem?_getD,List.getElem?_eq_none cap]

end ANTLocal.Ch15.SEDLPacket
