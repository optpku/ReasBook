/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch15.SEDLTrialReset
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch15.SEDLRelationDispatch
import Mathlib.Tactic

/-! Restore the complete input register bank for the modular powers and
division scan from a second descriptor before every in-range trial. -/
@[expose] public section
namespace ANTLocal.Ch15.SEDLRowPack
open ANTLocal.IntRAM AKS.IntProgram
open ANT.Ch4.AdaptiveDivision.StoreSafety
open ANT.Ch4.InverseMachine (boundedPath_final)
open ANTLocal.Ch15.SEDLTrialMachine
open CRT.BitRAM (NaturalWord)

def trialRegs : List ℕ := List.range' 205 49

theorem mem_trialRegs (j : ℕ) : j∈trialRegs ↔ 205≤j ∧ j<254 := by
  simp [trialRegs,List.mem_range']
  constructor
  · rintro ⟨i,hi,eq⟩
    omega
  · intro h
    exact ⟨j-205,by omega,by omega⟩

def prepareTrial (pc : ℕ) : Program := resetCode pc ++ reload 260 trialRegs

def Live (m z : Memory) (H w : ℕ) : Prop :=
  (∀j, 205≤j → j<254 → z j=m (H+260+j)) ∧ (∀j, stop w≤j → z j=m j)

theorem prepare_trial_run {P : Program} {pc w p B H base : ℕ} (m : Memory)
    (loc : Placed P pc (prepareTrial pc)) (anchor : m 258=(H:ℤ)) (desc : stop w≤H) (roomH : H+513≤B)
    (rdWidth : m (H+245)=(w:ℤ)) (rdBase : m (H+247)=(base:ℤ))
    (word : NaturalWord m base w p) (above : stop w≤base) (room : base+w≤B) (safe : StoreBound B m) :
    ∃ z, BoundedPath P ⟨pc,m⟩ ⟨pc+124,z⟩ (30144+6006*w) B ∧ BinaryHeap (stop w) z ∧
      NaturalWord z 260 w p ∧ z 258=(H:ℤ) ∧ Live m z H w := by
  have a := placed_append (xs:=resetCode pc) loc
  obtain ⟨u,path,heap,modulus,held,frame⟩ := reset_run m a.1 anchor desc (by omega) rdWidth rdBase word above room safe
  obtain ⟨z,ld,reads,keep⟩ := reload_run trialRegs (pc+26) u a.2 held (by dsimp [stop] at desc; omega)
    (fun j hj=>by have := (mem_trialRegs _).mp hj; omega)
    (fun j hj=>by have := (mem_trialRegs _).mp hj; omega) (boundedPath_final path)
  have noWrite (j : ℕ) (hi : 258≤j) : z j=u j :=
    keep j (by omega) (fun hj=>by have := (mem_trialRegs _).mp hj; omega)
  exact ⟨z,boundedPath_mono (boundedPath_trans path ld) (by change (30046+6006*w)+98≤_; omega),
    fun j hj top=>noWrite j (by omega) ▸ heap j hj top,
    modulus.transport (fun j _=>noWrite _ (by omega)),(noWrite 258 (by decide)).trans held,
    fun j lo hi=>(reads j ((mem_trialRegs _).mpr ⟨lo,hi⟩)).trans (frame _ (by omega)),
    fun j hi=>(noWrite j (by dsimp [stop] at hi; omega)).trans (frame j hi)⟩

def image (m : Memory) (H : ℕ) : Memory := fun j=>if j<259 then m (H+260+j) else m j

theorem live_word {m z : Memory} {H w B base l x : ℕ} {ptr size : Fin 259}
    (live : Live m z H w) (hiPtr : 205≤ptr.val ∧ ptr.val<254) (hiSize : 205≤size.val ∧ size.val<254)
    (word : Sample (image m H) ptr size base l (2*w) x B) (hi : stop w≤base) :
    AddressWord z ptr size w B base l x := by
  have high (j : ℕ) (lo : stop w≤j) : z j=image m H j := by
    simpa [image,show ¬j<259 by dsimp [stop] at lo; omega] using live.2 j lo
  have r1 : z ptr=image m H ptr := by simpa [image,ptr.isLt] using live.1 _ hiPtr.1 hiPtr.2
  have r2 : z size=image m H size := by simpa [image,size.isLt] using live.1 _ hiSize.1 hiSize.2
  exact ⟨hiPtr.1,hiSize.1,r1.trans word.pointer,r2.trans word.width,word.high,word.room,
    .inr (by dsimp [stop,square] at *; omega),word.bits.transport (fun j _=>high _ (by omega))⟩

theorem live_ready {p : ℕ} {m z : Memory} {H w B a b al el e : ℕ} (job : PowerInput) (x : ZMod p)
    (live : Live m z H w) (src : 205≤job.src.val ∧ job.src.val<254) (sz : 205≤job.size.val ∧ job.size.val<254)
    (ex : 205≤job.exp.val ∧ job.exp.val<254) (es : 205≤job.expSize.val ∧ job.expSize.val<254)
    (word : Sample (image m H) job.src job.size a al (2*w) x.val B)
    (pow : Sample (image m H) job.exp job.expSize b el (2*w) e B)
    (ab : stop w≤a) (bb : stop w≤b) (short : el≤w) : job.Ready z w B al el x e :=
  ⟨⟨a,b,live_word live src sz word ab,live_word live ex es pow bb,
      .inr (by dsimp [stop,bank] at *; omega),.inr (by dsimp [stop,bank] at *; omega)⟩,word.fits,short⟩

end ANTLocal.Ch15.SEDLRowPack
