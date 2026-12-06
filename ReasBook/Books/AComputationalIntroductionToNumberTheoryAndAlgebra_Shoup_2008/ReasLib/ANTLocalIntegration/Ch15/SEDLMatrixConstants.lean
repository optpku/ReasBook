/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch15.SEDLMatrixSetupPorts
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch15.SEDLInvertColumn
import Mathlib.Tactic

/-! Initialize all three arithmetic words required by Gaussian elimination
from the archived order q, including q-1 by an actual binary subtraction. -/
@[expose] public section
namespace ANTLocal.Ch15.SEDLRowPack
open ANTLocal.IntRAM AKS.IntProgram AKS.IntProgram.Cyclic
open ANT.Ch4.AdaptiveDivision.StoreSafety
open ANT.Ch4.InverseMachine (boundedPath_final)
open ANT.Ch4.TwoSquaresMachine.Assembly hiding reg jump
open ANT.Ch4.TwoSquaresMachine.Timing
open ANT.Ch4.ExtendedEuclid (occurs_seq)
open ANTLocal.Ch15.SEDLElim
open ANTLocal.Ch15.SEDLTrialMachine (setOne set_one_run Stable)
open CRT.BitRAM hiding bank

def constInit := seq (stagedTransfer ⟨244,184,185⟩ false) (seq (stagedTransfer ⟨233,233,185⟩ true)
  (seq (setOne 216 185) minusOne))

theorem constants_run {P : Program} {pc w B k tab flags qAt q : ℕ} [Fact q.Prime]
    (m : Memory) (loc : Occurs P pc constInit) (port : FinalPorts m w k tab flags qAt)
    (source : NaturalWord m qAt w q) (high : stopAt w≤qAt) (room : qAt+w≤B)
    (pos : 0<w) (heap : BinaryHeap (stopAt w) m) (safe : StoreBound B m) :
    ∃ z, BoundedPath P ⟨pc,m⟩ ⟨pc+49,z⟩ (20+33*w) B ∧ Constants (q:=q) z w ∧
      FinalPorts z w k tab flags qAt ∧ ∀ j,stopAt w≤j → z j=m j := by
  obtain ⟨p1,p⟩ := occurs_seq (a:=stagedTransfer ⟨244,184,185⟩ false) loc rfl
  obtain ⟨p2,r⟩ := occurs_seq (a:=stagedTransfer ⟨233,233,185⟩ true) p rfl
  obtain ⟨p3,p4⟩ := occurs_seq (a:=setOne 216 185) r rfl
  have loB (j : ℕ) : 259≤bank w j := by dsimp [bank]; omega
  have bounds : bank w 2+w≤B ∧ bank w 4+w≤B ∧ bank w 8+w≤B ∧ bank w 10+w≤B := by
    dsimp [bank,stopAt] at *; omega
  have stable {m z : Memory} {j : ℕ} (fr : Stable m z (bank w j) w) : ∀ r,128≤r → r<259 → z r=m r :=
    fun r lo hi=>fr _ lo (.inl (by have := loB j; omega))
  have retained {m z : Memory} {n j x : ℕ} (word : NaturalWord m (bank w n) w x)
      (fr : Stable m z (bank w j) w) (ne : n≠j) : NaturalWord z (bank w n) w x := by
    apply word.transport
    intro t ht
    apply fr _ (by have := loB n; omega)
    rcases Nat.lt_or_gt_of_ne ne with less|more
    · have le := Nat.mul_le_mul_right w (show n+1≤j by omega)
      rw [Nat.succ_mul n] at le
      exact .inl (by dsimp [bank]; omega)
    · have le := Nat.mul_le_mul_right w (show j+1≤n by omega)
      rw [Nat.succ_mul j] at le
      exact .inr (by dsimp [bank]; omega)
  obtain ⟨a,s1,copy,fr1⟩ := stagedTransfer_run P pc qAt (bank w 4) w B ⟨244,184,185⟩ m false p1
    (by decide) (by decide) (by decide) port.source port.main.modulus port.main.width
    (by dsimp [stopAt] at high; omega) (loB _) room bounds.2.1 (.inl (by dsimp [stopAt,bank] at *; omega)) safe
  have modA : NaturalWord a (bank w 4) w q := ⟨source.fits, fun j hj=>(copy j hj).trans (source.digits j hj)⟩
  have ap := port.keep (stable fr1)
  obtain ⟨b,s2,zeros,fr2⟩ := stagedTransfer_run P (pc+9) (bank w 8) (bank w 8) w B ⟨233,233,185⟩ a true p2
    (by decide) (by decide) (by decide) ap.zero ap.zero ap.main.width (loB _) (loB _) bounds.2.2.1 bounds.2.2.1
    (.inl le_rfl) (boundedPath_final s1)
  have zeroB : NaturalWord b (bank w 8) w 0 :=
    ⟨Nat.two_pow_pos _, fun j hj=>by simpa [bit] using zeros j hj⟩
  have bp := ap.keep (stable fr2)
  obtain ⟨c,s3,one,fr3⟩ := set_one_run P (pc+18) B (bank w 2) w 216 185 b p3 (by decide) (by decide)
    bp.one bp.main.width (loB _) bounds.1 pos (boundedPath_final s2)
  have cp := bp.keep (stable fr3)
  have modC := retained (retained modA fr2 (by decide)) fr3 (by decide)
  obtain ⟨z,s4,neg,fr4⟩ := minus_one_word P (pc+28) q (bank w 4) (bank w 2) (bank w 10) w B c p4
    cp.main.modulus cp.one cp.neg cp.main.width modC one ⟨loB _,loB _,loB _⟩ ⟨bounds.2.1,bounds.1,bounds.2.2.2⟩
    (.inr (.inl (by dsimp [bank]; omega))) (.inr (.inl (by dsimp [bank]; omega))) (boundedPath_final s3)
  have heapZ := heap_after_naturalWord (heap_after_naturalWord (heap_after_naturalWord (heap_after_naturalWord heap modA fr1) zeroB fr2) one fr3) neg fr4
  refine ⟨z,boundedPath_mono (boundedPath_trans s1 (boundedPath_trans s2 (boundedPath_trans s3 s4))) (by omega),
    ⟨heapZ,retained modC fr4 (by decide),neg,retained (retained zeroB fr3 (by decide)) fr4 (by decide)⟩,
    cp.keep (stable fr4),?_⟩
  intro j hj
  dsimp [stopAt] at hj
  exact (fr4 _ (by omega) (.inr (by dsimp [bank]; omega))).trans ((fr3 _ (by omega) (.inr (by dsimp [bank]; omega))).trans
    ((fr2 _ (by omega) (.inr (by dsimp [bank]; omega))).trans (fr1 _ (by omega) (.inr (by dsimp [bank]; omega)))))

end ANTLocal.Ch15.SEDLRowPack
