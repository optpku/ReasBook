/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch15.SEFTrialReturn
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch21.AKSMachine.PerfectPowers
import Mathlib.Tactic

/-! Check the sampled bit banks against the binary modulus. A raw
word outside the range jumps straight back to the proposal loop. -/
@[expose] public section
namespace ANTLocal.Ch15.SEFProduct
open ANTLocal.IntRAM AKS.IntProgram AKS.PowerRAM
open ANT.Ch4.AdaptiveDivision.StoreSafety ANT.Ch4.InverseMachine
open CRT.BitRAM

def cut (pc r yes no : ℕ) : Program :=
  [assign (reg 196) cmpRemaining] ++ compareCode (pc+1) r 195 yes no no

theorem cut_run (P : Program) (pc i yes no w a n B : ℕ) (m : Memory)
    (loc : Placed P pc (cut pc (190+i) yes no)) (idx : i<2) (ctrl : Ports m w)
    (word : NaturalWord m (bank w i) w a) (modulus : NaturalWord m (bank w 5) w n)
    (safe : StoreBound B m) (room : binaryStop w ≤ B) :
    ∃ z, BoundedPath P ⟨pc,m⟩ ⟨if a<n then yes else no,z⟩ (2+7*w) B ∧
      ∀ j, j≠cmpRemaining → j≠cmpA → j≠cmpB → z j=m j := by
  obtain ⟨first,next⟩ := placed_append (xs:=[assign (reg 196) cmpRemaining]) loc
  let s:=Function.update m cmpRemaining (w:ℤ)
  have go : BoundedPath P ⟨pc,m⟩ ⟨pc+1,s⟩ 1 B :=
    assign_path (first 0 (by decide)) (congrArg some ctrl.width) safe (by change w ≤ B;dsimp [binaryStop] at room;omega)
  have keeps (j : ℕ) (hi : 187 ≤ j) : s j=m j := Function.update_of_ne (by dsimp [cmpRemaining];omega : j≠cmpRemaining) _ _
  obtain ⟨z,cmp,frame⟩ := compare_words_run P (pc+1) (190+i) 195 (bank w i) (bank w 5) w a n B yes no no s next
    (by dsimp [bank];omega) (by dsimp [bank];omega)
    (by interval_cases i <;> dsimp [bank,binaryStop] at room ⊢ <;> omega) (by dsimp [bank,binaryStop] at room ⊢;omega)
    (by dsimp [cmpRemaining,cmpA,cmpB];omega) (by decide)
    ((keeps _ (by omega)).trans (ctrl.bankPtr i (by omega))) ((keeps _ (by decide)).trans (ctrl.bankPtr 5 (by decide))) (Function.update_self ..)
    (word.transport fun j _=>keeps _ (by dsimp [bank];omega)) (modulus.transport fun j _=>keeps _ (by dsimp [bank];omega)) (boundedPath_final go)
  simp only [ite_self] at cmp
  exact ⟨z,boundedPath_mono (boundedPath_trans go cmp) (by omega),fun j c a' b' => (frame j c a' b').trans (Function.update_of_ne c _ _)⟩

def guardPair (pc yes no : ℕ) := cut pc 190 (pc+8) no ++ cut (pc+8) 191 yes no

theorem guardPair_run (P : Program) (pc yes no w a d n B : ℕ) (m : Memory)
    (loc : Placed P pc (guardPair pc yes no)) (ctrl : Ports m w)
    (aw : NaturalWord m (bank w 0) w a) (dw : NaturalWord m (bank w 1) w d) (nw : NaturalWord m (bank w 5) w n)
    (safe : StoreBound B m) (room : binaryStop w ≤ B) :
    ∃ z, BoundedPath P ⟨pc,m⟩ ⟨if a<n ∧ d<n then yes else no,z⟩ (2*(2+7*w)) B ∧
      ∀ j, j≠cmpRemaining → j≠cmpA → j≠cmpB → z j=m j := by
  obtain ⟨first,second⟩ := placed_append (xs:=cut pc 190 (pc+8) no) loc
  obtain ⟨u,path,frame⟩ := cut_run P pc 0 (pc+8) no w a n B m first (by decide) ctrl aw nw safe room
  by_cases small : a<n
  · simp only [if_pos small] at path
    have keep (i : ℕ) (h : 187 ≤ i) := frame i (by dsimp [cmpRemaining];omega) (by dsimp [cmpA];omega) (by dsimp [cmpB];omega)
    have control : Ports u w := ⟨fun i hi => (keep _ (by omega)).trans (ctrl.bankPtr i hi),(keep _ (by decide)).trans ctrl.width,
      (keep _ (by decide)).trans ctrl.wide,(keep _ (by decide)).trans ctrl.zero,(keep _ (by decide)).trans ctrl.one,(keep _ (by decide)).trans ctrl.seed⟩
    obtain ⟨z,path2,fr⟩ := cut_run P (pc+8) 1 yes no w d n B u second (by decide) control
      (dw.transport fun j _ => keep _ (by dsimp [bank];omega)) (nw.transport fun j _ => keep _ (by dsimp [bank];omega))
      (boundedPath_final path) room
    exact ⟨z,by simpa [small,two_mul] using boundedPath_trans path path2,fun j c e f => (fr j c e f).trans (frame j c e f)⟩
  · exact ⟨u,by simpa [small] using boundedPath_mono path (show 2+7*w ≤ 2*(2+7*w) by omega),frame⟩

end ANTLocal.Ch15.SEFProduct
