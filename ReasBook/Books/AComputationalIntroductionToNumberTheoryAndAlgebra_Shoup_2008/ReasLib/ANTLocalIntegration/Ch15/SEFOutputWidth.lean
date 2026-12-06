/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch15.SEFTransferBank
import Mathlib.Tactic
@[expose] public section
namespace ANTLocal.Ch15.SEFProduct
open ANTLocal.IntRAM AKS.IntProgram
open ANT.Ch4.AdaptiveDivision (scanRemainder scanWidth trimBlock trimmedWidth)
open ANT.Ch4.AdaptiveDivision.StoreSafety ANT.Ch4.InverseMachine
open ANT.Ch4.TwoSquaresMachine.Timing (Occurs)
open CRT.BitRAM (NaturalWord)

def widthCode (pc source target:ℕ):Program:=
  [assign (reg source) scanRemainder,assign (reg 197) scanWidth]++
  (RandomIntRAM.deterministicCode (trimBlock.emit (pc+2))++[assign (reg trimmedWidth) target])

theorem width_run (P:Program) (pc source target a n w B x:ℕ) (m:Memory)
    (loc:Placed P pc (widthCode pc source target)) (src:188 ≤ source) (dst:target<64)
    (ready:ArithmeticReady n w B m) (address:m source=(a:ℤ)) (above:259 ≤ a)
    (room:a+2*w ≤ B) (word:NaturalWord m a (2*w) x):
    ∃z,BoundedPath P ⟨pc,m⟩ ⟨pc+10,z⟩ (5+12*w) B ∧
      ArithmeticReady n w B z ∧ z target=(x.size:ℤ) ∧
      ∀i,i≠scanRemainder→i≠scanWidth→i≠trimmedWidth→i≠19→i≠target→z i=m i:=by
  obtain ⟨setup,rest⟩:=placed_append (xs:=[assign (reg source) scanRemainder,assign (reg 197) scanWidth]) loc
  obtain ⟨body,exit⟩:=placed_append (xs:=RandomIntRAM.deterministicCode (trimBlock.emit (pc+2))) rest
  let u:=Function.update m scanRemainder (a:ℤ)
  have first:BoundedPath P ⟨pc,m⟩ ⟨pc+1,u⟩ 1 B:=assign_path (setup 0 (by change 0<2;decide))
    (congrArg some address) ready.safe (by change a ≤ B;omega)
  let v:=Function.update u scanWidth ((2*w:ℕ):ℤ)
  have wide:u 197=((2*w:ℕ):ℤ):=(Function.update_of_ne (by decide) _ _).trans ready.ctrl.wide
  have second:BoundedPath P ⟨pc+1,u⟩ ⟨pc+2,v⟩ 1 B:=assign_path (setup 1 (by change 1<2;decide))
    (congrArg some wide) (boundedPath_final first) (by change 2*w ≤ B;omega)
  have frameV (i:ℕ) (nr:i≠scanRemainder) (nw:i≠scanWidth):v i=m i:=
    (Function.update_of_ne nw _ _).trans (Function.update_of_ne nr _ _)
  have vw:NaturalWord v a (2*w) x:=word.transport (fun i hi=>frameV _ (by dsimp [scanRemainder];omega) (by dsimp [scanWidth];omega))
  have trim:Occurs P (pc+2) trimBlock:=fun i=>body i.val i.isLt
  obtain ⟨q,step,qw,qf⟩:=ANT.Ch4.InverseReadout.trimBlock_bounded P (pc+2) a (2*w) x B v trim
    (by omega) (by simp [v,u,scanWidth,scanRemainder]) (Function.update_self ..) vw.value vw.binary (boundedPath_final second) room
  have sizeBound:x.size ≤ 2*w:=Nat.size_le.mpr word.fits
  have exitAt:P.getD (pc+9) .halt=assign (reg trimmedWidth) target:=by
    change Placed P (pc+2+7) [assign (reg trimmedWidth) target] at exit
    simpa only [Nat.add_assoc,Nat.add_zero,List.getD_cons_zero]using exit 0 (by change 0<1;decide)
  let z:=Function.update q target (x.size:ℤ)
  have last:BoundedPath P ⟨pc+9,q⟩ ⟨pc+10,z⟩ 1 B:=assign_path exitAt (congrArg some qw) (boundedPath_final step)
    (by change x.size ≤ B;omega)
  have frame (i:ℕ) (nr:i≠scanRemainder) (nw:i≠scanWidth) (nt:i≠trimmedWidth) (np:i≠19) (out:i≠target):z i=m i:=
    (Function.update_of_ne out _ _).trans ((qf i np nt).trans (frameV i nr nw))
  have high (i:ℕ) (lo:188 ≤ i):z i=m i:=frame i (by dsimp [scanRemainder];omega)
    (by dsimp [scanWidth];omega) (by dsimp [trimmedWidth];omega) (by omega) (by omega)
  refine ⟨z,?_,ready.controls_frame (boundedPath_final last) (fun i lo hi=>high i lo) (fun i hi=>high i (by omega)),Function.update_self ..,frame⟩
  apply boundedPath_mono (boundedPath_trans first (boundedPath_trans second (boundedPath_trans step last)));omega
end ANTLocal.Ch15.SEFProduct
end
