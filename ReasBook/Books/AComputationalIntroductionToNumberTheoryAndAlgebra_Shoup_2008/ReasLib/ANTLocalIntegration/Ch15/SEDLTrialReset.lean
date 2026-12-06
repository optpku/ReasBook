/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch15.SEDLRowDescriptor
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch15.SEDLPowerKernel
import Mathlib.Tactic

/-! Prepare an arbitrary post-trial work area for reuse. Restore the field
modulus from its external word, zero every other internal heap cell, and
recover the bounded binary-heap invariant independently of prior contents. -/
@[expose] public section
namespace ANTLocal.Ch15.SEDLRowPack
open ANTLocal.IntRAM AKS.IntProgram
open ANT.Ch4.AdaptiveDivision.StoreSafety
open ANT.Ch4.InverseMachine (boundedPath_final)
open ANT.Ch4.TwoSquaresMachine.Timing (Occurs)
open ANTLocal.Ch15.SEDLElim.Control
open ANTLocal.Ch15.SEDLTrialMachine (paddedCopy padded_copy_run stop)
open CRT.BitRAM (NaturalWord bit)

def resetInit : List Cmd := [⟨255,.mul,.lit 1000,.adr 245⟩,offset 255 255 5005,put 254 260,put 259 0]
def resetPorts : List ℕ := [245,247]
def resetCode (pc : ℕ) : Program := reload 0 resetPorts ++ (tape resetInit ++
  ANTLocal.RandomIntRAM.deterministicCode ((paddedCopy 247 254 245 255).emit (pc+8)))

theorem reset_run {P : Program} {pc w p B H base : ℕ} (m : Memory) (loc : Placed P pc (resetCode pc))
    (anchor : m 258=(H:ℤ)) (desc : stop w≤H) (roomH : H+247≤B)
    (rdWidth : m (H+245)=(w:ℤ)) (rdBase : m (H+247)=(base:ℤ))
    (word : NaturalWord m base w p) (above : stop w≤base) (room : base+w≤B) (safe : StoreBound B m) :
    ∃ z, BoundedPath P ⟨pc,m⟩ ⟨pc+26,z⟩ (30046+6006*w) B ∧
      BinaryHeap (stop w) z ∧ NaturalWord z 260 w p ∧ z 258=(H:ℤ) ∧ ∀ j, stop w≤j → z j=m j := by
  have p1 := placed_append (xs:=reload 0 resetPorts) loc
  have p2 := placed_append (xs:=tape resetInit) p1.2
  have atCopy : Occurs P (pc+8) (paddedCopy 247 254 245 255) := fun j=>p2.2 j.val j.isLt
  have low (j : ℕ) (hj : j∈resetPorts) : j≤247 := by simp [resetPorts] at hj; omega
  obtain ⟨a,load,rd,fa⟩ := reload_run resetPorts pc m p1.1 anchor (by dsimp [stop] at desc; omega)
    (fun j hj=>by have := low j hj; omega) (fun j hj=>by have := low j hj; omega) safe
  have wp : a 245=(w:ℤ) := (rd 245 (by decide)).trans rdWidth
  have pp : a 247=(base:ℤ) := (rd 247 (by decide)).trans rdBase
  have lim : 5265+1000*w≤B := by dsimp [stop] at above; omega
  let b := eval resetInit a
  have bds : (((1000*w:ℕ):ℤ).natAbs≤B) ∧ (((1000*w+5005:ℕ):ℤ).natAbs≤B) ∧ 260≤B := by
    simp only [Int.natAbs_natCast]; omega
  push_cast at bds
  have fits : Fits B resetInit a := by
    simpa [resetInit,Fits,Cmd.apply,Cmd.value,Arg.read,Op.apply,offset,put,wp] using bds
  have init := execute P (pc+4) B a resetInit p2.1 fits (boundedPath_final load)
  have regs : b 254=260 ∧ b 255=((5005+1000*w:ℕ):ℤ) ∧ b 259=0 := by
    simp [b,resetInit,eval,Cmd.apply,Cmd.value,Arg.read,Op.apply,offset,put,wp,add_comm]
  have fb (j : ℕ) (h : j≠254 ∧ j≠255 ∧ j≠259) : b j=a j := by
    apply ANTLocal.Ch15.SEDLElim.Control.frame
    intro op mem
    simp only [resetInit,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl <;> simp_all [offset,put]
  have left (j : ℕ) (h : stop w≤j) : b j=m j := by
    dsimp [stop] at h
    exact (fb j (by omega)).trans (fa _ (by omega) (fun mem=>by have := low _ mem; omega))
  have src := word.transport (fun j _=>left _ (by omega))
  obtain ⟨z,path,bits,fr⟩ := padded_copy_run P (pc+8) B base 260 w (5005+1000*w) p 247 254 245 255 b atCopy
    (by intro j mem; simp only [List.mem_cons,List.not_mem_nil,or_false] at mem; rcases mem with rfl|rfl|rfl|rfl <;> decide)
    ((fb _ (by decide)).trans pp) regs.1 ((fb _ (by decide)).trans wp) regs.2.1
    (by dsimp [stop] at above; omega) (by decide) room (by omega) (by omega)
    (.inr (by dsimp [stop] at above; omega)) src (boundedPath_final init)
  have owned := (fr 258 (by decide) (.inl (by decide))).trans ((fb _ (by decide)).trans ((fa _ (by decide) (by decide)).trans anchor))
  refine ⟨z,boundedPath_mono (boundedPath_trans load (boundedPath_trans init path)) (by change 4+(4+(8+6*(w+(5005+1000*w))))≤_; omega),
    ?_,⟨word.fits,fun j hj=>bits.digits j (by omega)⟩,owned,fun j hj=>
    (fr j (by dsimp [stop] at hj; omega) (.inr (by dsimp [stop] at hj; omega))).trans (left j hj)⟩
  intro j lo hi
  by_cases eq : j=259
  · subst j
    rw [fr 259 (by decide) (.inl (by decide)),regs.2.2]
    decide
  · have bound : j-260<5005+1000*w := by dsimp [stop] at hi; omega
    have digit := bits.digits (j-260) bound
    rw [show 260+(j-260)=j by omega] at digit
    rw [digit]
    unfold bit
    omega

end ANTLocal.Ch15.SEDLRowPack
