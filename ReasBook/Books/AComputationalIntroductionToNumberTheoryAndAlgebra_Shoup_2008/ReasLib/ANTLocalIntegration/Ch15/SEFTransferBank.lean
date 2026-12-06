/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch15.SEFRootAtom
import Mathlib.Tactic
@[expose] public section
namespace ANTLocal.Ch15.SEFProduct
open ANTLocal.IntRAM
open ANT.Ch4.AdaptiveDivision.StoreSafety ANT.Ch4.InverseMachine
open ANT.Ch4.TwoSquaresMachine.Assembly ANT.Ch4.TwoSquaresMachine.Timing
open CRT.BitRAM (NaturalWord stagedTransfer stagedTransfer_run)

theorem bank_mono {i j:ℕ} (h:i ≤ j) (w:ℕ):bank w i ≤ bank w j:=by
  unfold bank;gcongr
theorem bank_next (w i:ℕ):bank w i+2*w=bank w (i+1):=by unfold bank;ring
theorem bank_end {i j:ℕ} (h:i < j) (w:ℕ):bank w i+2*w ≤ bank w j:=by rw [bank_next];exact bank_mono h _
def copyBank (i j:ℕ):=stagedTransfer ⟨190+i,190+j,197⟩ false

/-- Full word transfer between binary banks, preserving the modulus,
binary heap and addresses outside the destination. -/
theorem copy_bank_run (P:Program) (pc n w B i j a:ℕ) (m:Memory) (loc:Occurs P pc (copyBank i j))
    (env:ArithmeticReady n w B m) (isrc:i < 6) (idst:j < 5) (ne:i≠j) (word:NaturalWord m (bank w i) (2*w) a):
    ∃ z,BoundedPath P ⟨pc,m⟩ ⟨pc+9,z⟩ (4+6*(2*w)) B  ∧  ArithmeticReady n w B z  ∧
      NaturalWord z (bank w j) (2*w) a  ∧   ∀ k,188 ≤ k → (k < bank w j  ∨ bank w j+2*w ≤ k) → z k=m k := by
  have room:=env.cap
  have lim:bank w 6 ≤ binaryStop w:=by dsimp [bank,binaryStop];omega
  have sep:bank w j+2*w ≤ bank w i  ∨ bank w i+2*w ≤ bank w j:=by
    rcases Nat.lt_or_gt_of_ne ne with h|h
    · exact .inr (bank_end h w)
    · exact .inl (bank_end h w)
  obtain ⟨z,move,copied,fr⟩:=stagedTransfer_run P pc (bank w i) (bank w j) (2*w) B ⟨190+i,190+j,197⟩ m false loc
    (by change 128≤190+i;omega) (by change 128≤190+j;omega) (by change 128≤197;decide) (env.ctrl.bankPtr i isrc) (env.ctrl.bankPtr j (by omega)) env.ctrl.wide
    (by dsimp [bank];omega) (by dsimp [bank];omega) ((bank_end isrc w).trans (lim.trans room))
    ((bank_end (show j < 6 by omega) w).trans (lim.trans room)) (by omega) env.safe
  have out:NaturalWord z (bank w j) (2*w) a:=⟨word.fits,fun d hd=>(copied d hd).trans (word.digits d hd)⟩
  have stable (k:ℕ) (lo:188 ≤ k) (away:k < bank w j  ∨ bank w j+2*w ≤ k):=fr k (by omega) away
  exact ⟨z,move,env.word_frame (by dsimp [bank];omega) (bank_end idst w) (boundedPath_final move) stable out.binary,out,stable⟩
end ANTLocal.Ch15.SEFProduct
