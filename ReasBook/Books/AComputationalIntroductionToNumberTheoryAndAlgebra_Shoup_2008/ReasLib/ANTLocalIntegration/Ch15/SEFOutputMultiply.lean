/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch15.SEFProposalTrial
import Mathlib.Tactic
@[expose] public section
namespace ANTLocal.Ch15.SEFProduct
open ANTLocal.IntRAM
open ANT.Ch4.AdaptiveDivision.StoreSafety ANT.Ch4.InverseMachine
open ANT.Ch4.TwoSquaresMachine.Assembly ANT.Ch4.TwoSquaresMachine.Timing
open ANT.Ch4.ExtendedEuclid (occurs_seq)
open CRT.BitRAM (NaturalWord)
open CRT.BitRAM (stagedTransfer stagedTransfer_run)
open Ch3.SignedArithmetic (accurate accurate_seq)

structure ArithmeticReady (n w B : ℕ) (m : Memory) : Prop where
  ctrl : Ports m w
  modulus : NaturalWord m (bank w 5) w n
  heap : BinaryHeap (binaryStop w) m
  safe : StoreBound B m
  cap : binaryStop w≤B

def accumulate := seq (call false) (stagedTransfer ⟨193,192,197⟩ false)
def accumCost (w : ℕ) := 7+productTicks w+(4+6*(2*w))

set_option maxHeartbeats 3600000 in
/-- Keep the updated product in the accumulator bank, so the identical
physical subroutine can be called repeatedly on small or full-width
multipliers. In particular the multiplier itself survives each call. -/
theorem accumulate_run (P : Program) (pc n w B x y : ℕ) (m : Memory) (code : Occurs P pc accumulate)
    (s : ArithmeticReady n w B m) (acc : NaturalWord m (bank w 2) (2*w) x)
    (factor : NaturalWord m (bank w 1) (2*w) y) (nx : x<n) (ny : y<n) (hw : 0<w) (space : 2*n≤2^w) :
    ∃ z, BoundedPath P ⟨pc,m⟩ ⟨pc+162,z⟩ (accumCost w) B ∧ ArithmeticReady n w B z ∧
      NaturalWord z (bank w 2) (2*w) (x*y%n) ∧ NaturalWord z (bank w 1) (2*w) y ∧
      ∀ j, 188≤j → (j<bank w 2 ∨ bank w 5≤j) → z j=m j := by
  have length : accurate (call false) := accurate_seq (fun _=>rfl) (accurate_seq (fun _=>rfl) (accurate_seq (fun _=>rfl) (fun _=>rfl)))
  obtain ⟨mul,copy⟩:=occurs_seq (a:=call false) code (length _)
  change Occurs P (pc+153) _ at copy
  obtain ⟨u,path,res,heap,ctrl,frame⟩:=call_run P pc w B x y n m false mul s.ctrl
    (acc.fit_narrow (by omega) (by omega)) factor s.modulus (by omega) hw space nx ny s.heap s.safe s.cap
  change NaturalWord u (bank w 3) (2*w) (x*y%n) at res
  have room:=s.cap
  obtain ⟨z,cp,written,save⟩:=stagedTransfer_run P (pc+153) (bank w 3) (bank w 2) (2*w) B ⟨193,192,197⟩ u false copy
    (by decide) (by decide) (by decide) (ctrl.bankPtr 3 (by decide)) (ctrl.bankPtr 2 (by decide)) ctrl.wide
    (by dsimp [bank];omega) (by dsimp [bank];omega) (by dsimp [bank,binaryStop] at room ⊢;omega)
    (by dsimp [bank,binaryStop] at room ⊢;omega) (.inl (by dsimp [bank];omega)) (boundedPath_final path)
  have same (j : ℕ) (hj:188≤j) (sep:j<bank w 2 ∨ bank w 5≤j) : z j=m j :=
    (save _ (by omega) (by dsimp [bank] at sep ⊢;omega)).trans
      (frame j (by omega) (by change j<bank w 3 ∨ bank w 3+2*w ≤ j;dsimp [bank] at sep ⊢;omega)
        (by dsimp [bank] at sep ⊢;omega))
  have output : NaturalWord z (bank w 2) (2*w) (x*y%n) :=
    ⟨res.fits,fun i hi=>(written i hi).trans (res.digits i hi)⟩
  have regs (j : ℕ) (lo:188≤j) (hi:j<259) := same j lo (.inl (by dsimp [bank];omega))
  have env : Ports z w := by
    constructor
    · intro i hi;exact (regs _ (by omega) (by omega)).trans (s.ctrl.bankPtr i hi)
    all_goals apply (regs _ (by decide) (by decide)).trans
    all_goals first | exact s.ctrl.width|exact s.ctrl.wide|exact s.ctrl.zero|exact s.ctrl.one|exact s.ctrl.seed
  refine ⟨z,boundedPath_trans path cp,⟨env,s.modulus.transport (fun i _=>same _ (by dsimp [bank];omega) (.inr (by omega))),?_,
    boundedPath_final cp,room⟩,output,factor.transport (fun i hi=>same _ (by dsimp [bank];omega) (.inl (by dsimp [bank];omega))),same⟩
  intro j lo hi
  by_cases inside : bank w 2≤j ∧ j<bank w 2+2*w
  · have bit:=output.binary (j-bank w 2) (by omega)
    rw [Nat.add_sub_of_le inside.1] at bit;rcases bit with zero|one <;>omega
  · rw [save _ (by omega) (by omega)];exact heap j lo hi

end ANTLocal.Ch15.SEFProduct
