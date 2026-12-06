/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch15.SEDLPacketInput
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch15.SEFSetupDynamic
import Mathlib.Tactic
@[expose] public section
namespace ANTLocal.Ch15.SEDLPacket
open ANTLocal.IntRAM AKS.IntProgram SEDLInput
open ANT.Ch4.AdaptiveDivision.StoreSafety ANT.Ch4.InverseMachine CRT.BinaryMerge
open CRT.BitRAM (NaturalWord)
open ANT.Ch4.TwoSquaresMachine.Timing (Occurs)

def payloadAddress (xs pre : List ℤ) := archive (serialize xs).length+headerOffset pre+1

theorem payload_room (pre rest : List ℤ) (n : ℕ) :
    let xs:=pre++(n:ℤ)::rest
    payloadAddress xs pre+(binaryDigits n).length ≤ storeCap (serialize xs).length := by
  simp [payloadAddress,headerOffset,archive,storeCap,serialize,List.flatMap_append,serializeInteger]
  omega

theorem Saved.frame {m z : Memory} {r s : ℕ} {ws : List ℕ} (old : Saved m r s ws)
    (keep : ∀i,r ≤ i → i<r+2*ws.length → z i=m i) : Saved z r s ws := by
  induction ws generalizing r s with
  | nil=>trivial
  | cons w ws ih=>
    simp only [List.length_cons] at keep
    exact ⟨(keep _ le_rfl (by omega)).trans old.1,(keep _ (by omega) (by omega)).trans old.2.1,
      ih old.2.2 (fun i left right=>keep _ (by omega) (by omega))⟩

theorem ArchivedFields.frame {m z : Memory} {xs : List ℤ} (f : ArchivedFields m (archive (serialize xs).length) xs)
    (keep : ∀i,archive (serialize xs).length ≤ i → i < storeCap (serialize xs).length → z i=m i) :
    ArchivedFields z (archive (serialize xs).length) xs := by
  intro pre rest n eq
  obtain ⟨hdr,word⟩:=f pre rest n eq
  have room:=payload_room pre rest n
  rw [←eq] at room
  unfold payloadAddress at room
  exact ⟨(keep _ (Nat.le_add_right _ _) (by omega)).trans hdr,
    word.transport (fun i hi=>keep _ (by omega) (by omega))⟩

def parameterPorts : List ControlWrite := [.copy 240 0,⟨258,.add,reg 234,imm (-261)⟩]
def parameterCode (pc : ℕ) : Program :=
  RandomIntRAM.deterministicCode ((controlTape parameterPorts).emit pc) ++ SEFParameterSetup.tape (pc+2)

set_option maxRecDepth 4096 in
theorem decode_parameter (P : Program) (pc p q y g a B : ℕ) (m : Memory)
    (loc : Placed P pc (parameterCode pc)) :
    let xs:=packet p q y g a
    let l:=(serialize xs).length
    let M:=storeCap l
    m 0=(M:ℤ) → Saved m 230 (packetSign xs) (widths xs) → ArchivedFields m (archive l) xs →
    StoreBound M m → M≤B → y≤B →
    ∃ z t, t ≤ 4*y+9*(binaryDigits y).length+9 ∧ run P ⟨pc,m⟩ t=some ⟨pc+20,z⟩ ∧
      z 220=(y:ℤ) ∧ z 240=(M:ℤ) ∧ Saved z 230 (packetSign xs) (widths xs) ∧ ArchivedFields z (archive l) xs ∧
      (∀ i,259 ≤ i → z i=m i) ∧ (∀ j≤t,∀ v,run P ⟨pc,m⟩ j=some v → StoreBound B v.memory) ∧
      (∀ j≤t,∀ v,run P ⟨pc,m⟩ j=some v → StoreBound (M*(j+1)) v.memory) ∧ y≤M*(t+1) := by
  intro xs l M cursor saved fields safe mb yb
  let addr:=payloadAddress xs [p,q]
  let v:=addr-261
  have address : m 234=(addr:ℤ) := by
    have ptr:=saved.2.2.2.2.1
    convert ptr using 1
    simp [addr,payloadAddress,headerOffset,packetSign,serializeInteger,xs,packet]
    omega
  have high : 261≤addr := by dsimp [addr,payloadAddress,archive];omega
  have room : addr+(binaryDigits y).length≤M := payload_room [p,q] [g,a] y
  obtain ⟨header,word⟩:=fields [p,q] [g,a] y rfl
  let a0:=Function.update m 240 (M:ℤ)
  let u:=Function.update a0 258 (v:ℤ)
  have prep : ControlTrace M parameterPorts m u := by
    apply ControlTrace.next (x:=(M:ℤ)) (y:=0) (z:=(M:ℤ))
    · exact congrArg some cursor
    · rfl
    · simp [arithmetic,ControlWrite.copy]
    · exact le_rfl
    change ControlTrace M (parameterPorts.drop 1) a0 u
    apply ControlTrace.next (x:=(addr:ℤ)) (y:=(-261)) (z:=(v:ℤ))
    · exact congrArg some ((Function.update_of_ne (by decide) _ _).trans address)
    · rfl
    · simp only [arithmetic,Option.some.injEq];dsimp [v];omega
    · change v≤M;dsimp [v];omega
    exact .empty _
  obtain ⟨site,body⟩:=placed_append (xs:=RandomIntRAM.deterministicCode ((controlTape parameterPorts).emit pc)) loc
  have fetch : Occurs P pc (controlTape parameterPorts) := fun i=>site i.val (by change i.val<2;exact i.isLt)
  have first:=controlTape_run P pc M parameterPorts m u fetch prep safe
  have keep (i : ℕ) (h : 258 < i) : u i=m i := (Function.update_of_ne (by omega) _ _).trans (Function.update_of_ne (by omega) _ _)
  have B0 : archive l ≥8192 := by dsimp [archive];omega
  have big : 8192 ≤ archive (serialize xs).length := by dsimp [archive];omega
  have addrEq : addr=archive l+headerOffset [p,q]+1 := rfl
  have haddr : 260+v=archive l+headerOffset [p,q] := by change 260+(addr-261)=_;omega
  have daddr : 261+v=addr := by dsimp [v];omega
  obtain ⟨z,n,ticks,done,par,fr,all,dyn,spent⟩:=SEFParameterSetup.setup_all P (pc+2) v y M B u body
    (by rw [daddr];exact room) (Function.update_self ..) (by rw [haddr,keep _ (by omega)];exact header)
    (fun i hi=>by rw [daddr,keep _ (by omega),ANT.Ch4.AdaptiveDivision.binaryDigits_at];exact word.digits i hi)
    (boundedPath_final first) mb yb
  obtain ⟨k,kBound,past,small⟩:=first
  change k≤2 at kBound
  change run P ⟨pc,m⟩ k=some ⟨pc+2,u⟩ at past
  have next (j : ℕ) : run P ⟨pc,m⟩ (k+j)=run P ⟨pc+2,u⟩ j := by
    rw [SEFParameterSetup.setupRun_add,past];rfl
  have preserve (i : ℕ) (lo : 226 ≤ i) (x : i≠240) (h : i≠258) : z i=m i := by
    exact (fr i lo).trans ((Function.update_of_ne h _ _).trans (Function.update_of_ne x _ _))
  refine ⟨z,k+n,by omega,?_,par,(fr _ (by decide)).trans ((Function.update_of_ne (by decide : (240:ℕ)≠258) _ _).trans (Function.update_self ..)),saved.frame (fun i lo hi=>preserve i
    (by omega) (by change i<230+2*5 at hi;omega) (by change i<230+2*5 at hi;omega)),fields.frame (fun i hi _=>preserve i
    (by omega) (by omega) (by omega)),(fun i hi=>preserve i (by omega) (by omega) (by omega)),?_,?_,by nlinarith⟩
  · rw [next];simpa only [Nat.add_assoc,Nat.reduceAdd] using done
  · intro j hj st run
    by_cases below : j≤k
    · exact fun i=>(small j below st run i).trans mb
    · rw [show j=k+(j-k) by omega,next] at run
      exact all _ (by omega) st run
  · intro j hj st run
    by_cases below : j≤k
    · exact fun i=>(small j below st run i).trans (Nat.le_mul_of_pos_right _ (by omega))
    · rw [show j=k+(j-k) by omega,next] at run
      exact fun i=>(dyn _ (by omega) st run i).trans (Nat.mul_le_mul_left _ (by omega))

end ANTLocal.Ch15.SEDLPacket
