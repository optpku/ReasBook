/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch15.SEFOutputWidth
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch15.SEFOutputDifference
import Mathlib.Tactic
@[expose] public section
namespace ANTLocal.Ch15.SEFProduct
open ANTLocal.IntRAM
open ANT.Ch4.AdaptiveDivision.StoreSafety ANT.Ch4.InverseMachine
open ANT.Ch4.TwoSquaresMachine.Assembly ANT.Ch4.TwoSquaresMachine.Timing
open ANT.Ch4.ExtendedEuclid (occurs_seq)
open CRT.BitRAM (NaturalWord stagedTransfer stagedTransfer_run)

def modulusBank:Block:=seq (stagedTransfer ⟨192,192,197⟩ true) (stagedTransfer ⟨195,192,196⟩ false)

theorem modulus_bank_run (P:Program) (pc n w B:ℕ) (m:Memory) (loc:Occurs P pc modulusBank)
    (env:ArithmeticReady n w B m):
    ∃z,BoundedPath P ⟨pc,m⟩ ⟨pc+18,z⟩ (8+18*w) B ∧ ArithmeticReady n w B z ∧
      NaturalWord z (bank w 2) (2*w) n ∧
      ∀k,188 ≤ k→(k<bank w 2 ∨ bank w 2+2*w ≤ k)→z k=m k:=by
  obtain ⟨clear,copy⟩:=occurs_seq (a:=stagedTransfer ⟨192,192,197⟩ true) loc rfl
  have room:=env.cap
  obtain ⟨u,p,uz,uf⟩:=stagedTransfer_run P pc (bank w 2) (bank w 2) (2*w) B ⟨192,192,197⟩ m true clear
    (by decide) (by decide) (by decide) (env.ctrl.bankPtr 2 (by decide)) (env.ctrl.bankPtr 2 (by decide)) env.ctrl.wide
    (by dsimp [bank];omega) (by dsimp [bank];omega)
    (by dsimp [bank,binaryStop]at room ⊢;omega) (by dsimp [bank,binaryStop]at room ⊢;omega) (.inl le_rfl) env.safe
  simp only [if_true]at uz
  have zero:NaturalWord u (bank w 2) (2*w) 0:=NaturalWord.zero uz
  have ur:ArithmeticReady n w B u:=env.word_frame (by dsimp [bank];omega) (by dsimp [bank];omega)
    (boundedPath_final p) (fun k lo hi=>uf k (by omega) hi) zero.binary
  obtain ⟨z,q,zw,zf⟩:=stagedTransfer_run P (pc+9) (bank w 5) (bank w 2) w B ⟨195,192,196⟩ u false copy
    (by decide) (by decide) (by decide) (ur.ctrl.bankPtr 5 (by decide)) (ur.ctrl.bankPtr 2 (by decide)) ur.ctrl.width
    (by dsimp [bank];omega) (by dsimp [bank];omega)
    (by dsimp [bank,binaryStop]at room ⊢;omega) (by dsimp [bank,binaryStop]at room ⊢;omega) (.inl (by dsimp [bank];omega)) ur.safe
  try simp only [if_false]at zw
  have narrow:NaturalWord z (bank w 2) w n:=⟨ur.modulus.fits,fun i hi=>(zw i hi).trans (ur.modulus.digits i hi)⟩
  have wide:NaturalWord z (bank w 2) (2*w) n:=narrow.pad (by omega) (by
    intro i wi hi;rw [zf _ (by dsimp [bank];omega) (.inr (by omega))];exact uz i hi)
  refine ⟨z,?_,ur.word_frame (by dsimp [bank];omega) (by dsimp [bank];omega) (boundedPath_final q)
    (fun k lo hi=>zf k (by omega) hi) narrow.binary,wide,?_⟩
  · apply boundedPath_mono (boundedPath_trans p q);omega
  · intro k lo hi
    exact (zf k (by omega) (by omega)).trans (uf k (by omega) hi)

def gcdBanks:Block:=seq (copyBank 3 1) modulusBank

theorem gcd_banks_run (P:Program) (pc n w B d:ℕ) (m:Memory) (loc:Occurs P pc gcdBanks)
    (env:ArithmeticReady n w B m) (word:NaturalWord m (bank w 3) (2*w) d):
    ∃z,BoundedPath P ⟨pc,m⟩ ⟨pc+27,z⟩ (12+30*w) B ∧ ArithmeticReady n w B z ∧
      NaturalWord z (bank w 1) (2*w) d ∧ NaturalWord z (bank w 2) (2*w) n:=by
  obtain ⟨copy,rest⟩:=occurs_seq (a:=copyBank 3 1) loc rfl
  obtain ⟨u,p,ur,uw,uf⟩:=copy_bank_run P pc n w B 3 1 d m copy env (by decide) (by decide) (by decide) word
  obtain ⟨z,q,zr,zw,zf⟩:=modulus_bank_run P (pc+9) n w B u rest ur
  refine ⟨z,?_,zr,uw.transport (fun i hi=>zf _ (by dsimp [bank];omega) (.inl (by dsimp [bank];omega))),zw⟩
  apply boundedPath_mono (boundedPath_trans p q);omega
end ANTLocal.Ch15.SEFProduct
end
