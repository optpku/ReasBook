/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch15.SEFOutputPower
import Mathlib.Tactic
@[expose] public section
namespace ANTLocal.Ch15.SEFProduct
open ANTLocal.IntRAM AKS.IntProgram
open ANT.Ch4.AdaptiveDivision.StoreSafety ANT.Ch4.InverseMachine
open ANT.Ch4.TwoSquaresMachine.Assembly ANT.Ch4.TwoSquaresMachine.Timing
open ANT.Ch4.ExtendedEuclid (occurs_seq)
open CRT.BitRAM (bit NaturalWord stagedTransfer stagedTransfer_run)
open Ch3.SignedArithmetic (accurate accurate_seq)

/-- After writing a bit word into bank zero, one or two, carry forward the
arithmetic machine invariant, including the individual bits of the modulus. -/
theorem ArithmeticReady.word_frame {n w B : ℕ} {m z : Memory} (s:ArithmeticReady n w B m)
    {dst len : ℕ} (low : 259 ≤ dst) (sep : dst+len ≤ bank w 5) (safe:StoreBound B z)
    (frame :  ∀ i,188 ≤ i  →  (i < dst  ∨ dst+len ≤ i)  →  z i=m i)
    (bits :  ∀ i < len,z (dst+i)=0  ∨  z (dst+i)=1) : ArithmeticReady n w B z := by
  have small (i:ℕ) (lo:188 ≤ i) (hi:i < 259):z i=m i:=frame i lo (.inl (by omega))
  refine ⟨?_,s.modulus.transport (fun i _=>frame _ (by dsimp [bank];omega) (.inr (by omega))),?_,safe,s.cap⟩
  · constructor
    · intro i hi;exact (small _ (by omega) (by omega)).trans (s.ctrl.bankPtr i hi)
    all_goals apply (small _ (by decide) (by decide)).trans
    all_goals first|exact s.ctrl.width|exact s.ctrl.wide|exact s.ctrl.zero|exact s.ctrl.one|exact s.ctrl.seed
  · intro i lo hi
    by_cases inside : dst ≤ i  ∧  i < dst+len
    · have b:=bits (i-dst) (by omega)
      rw [Nat.add_sub_of_le inside.1] at b;rcases b with b|b  <;>omega
    · rw [frame i (by omega) (by omega)];exact s.heap i lo hi

/-- A few outer loop registers can be updated while the arithmetic
ports, modulus and binary workspace retain their values. -/
theorem ArithmeticReady.controls_frame {n w B : ℕ} {m z : Memory} (s:ArithmeticReady n w B m)
    (safe:StoreBound B z) (low :  ∀ i,188 ≤ i  →  i < 198  →  z i=m i)
    (high :  ∀ i,240 ≤ i  →  z i=m i) : ArithmeticReady n w B z := by
  refine ⟨?_,s.modulus.transport (fun i _=>high _ (by dsimp [bank];omega)),?_,safe,s.cap⟩
  · constructor
    · intro i hi;exact (low _ (by omega) (by omega)).trans (s.ctrl.bankPtr i hi)
    · exact (low _ (by decide) (by decide)).trans s.ctrl.width
    · exact (low _ (by decide) (by decide)).trans s.ctrl.wide
    · exact (high _ (by decide)).trans s.ctrl.zero
    · exact (high _ (by decide)).trans s.ctrl.one
    · exact (high _ (by decide)).trans s.ctrl.seed
  · intro i lo hi;rw [high i (by omega)];exact s.heap i lo hi

def rootAtom := seq (stagedTransfer ⟨221,191,196⟩ false) accumulate
def rootAtomCost (w:ℕ):=4+6*w+accumCost w
set_option maxHeartbeats 3000000 in
theorem rootAtomLength : accurate rootAtom := accurate_seq (accurate_seq (fun _=>rfl) (fun _=>rfl)) accumLength

/-- Fetch the next stored root from outside the binary banks. The product
is reduced in place and the zero high half of the multiplier survives. -/
theorem root_atom_run (P:Program) (pc n w B x a src:ℕ) (m:Memory) (code:Occurs P pc rootAtom)
    (s:ArithmeticReady n w B m) (hw:0 < w) (space:2*n ≤ 2^w) (xn:x < n) (an:a < n)
    (acc:NaturalWord m (bank w 2) (2*w) x) (root:NaturalWord m src w a)
    (top:binaryStop w ≤ src) (cap:src+w ≤ B) (ptr:m 221=(src:ℤ))
    (pad: ∀ i,w ≤ i → i < 2*w → m (bank w 1+i)=0) :
    ∃ z,BoundedPath P ⟨pc,m⟩ ⟨pc+171,z⟩ (rootAtomCost w) B  ∧  ArithmeticReady n w B z  ∧
      NaturalWord z (bank w 2) (2*w) (x*a%n)  ∧  ( ∀ i,w ≤ i → i < 2*w → z (bank w 1+i)=0)  ∧
       ∀ i,188 ≤ i  →  (i < bank w 1  ∨ bank w 5 ≤ i)  →  z i=m i := by
  obtain ⟨cp,prod⟩:=occurs_seq (a:=stagedTransfer ⟨221,191,196⟩ false) code rfl
  change Occurs P (pc+9) accumulate at prod
  have room:=s.cap
  obtain ⟨u,move,written,frame⟩:=stagedTransfer_run P pc src (bank w 1) w B ⟨221,191,196⟩ m false cp
    (by decide) (by decide) (by decide) ptr (s.ctrl.bankPtr 1 (by decide)) s.ctrl.width
    (by dsimp [binaryStop] at top;omega) (by dsimp [bank];omega) cap (by dsimp [bank,binaryStop] at room ⊢;omega)
    (.inl (by dsimp [bank,binaryStop] at top ⊢;omega)) s.safe
  have word : NaturalWord u (bank w 1) w a:=⟨root.fits,fun i hi=>(written i hi).trans (root.digits i hi)⟩
  have padU (i:ℕ) (wi:w ≤ i) (hi:i < 2*w):u (bank w 1+i)=0:=
    (frame _ (by dsimp [bank];omega) (.inr (by omega))).trans (pad i wi hi)
  have sess := s.word_frame (by dsimp [bank];omega) (by dsimp [bank];omega) (boundedPath_final move)
    (fun i lo away=>frame i (by omega) away) word.binary
  obtain ⟨z,mul,out,res,factor,save⟩:=accumulate_run P (pc+9) n w B x a u prod sess
    (acc.transport (fun i _=>frame _ (by dsimp [bank];omega) (.inr (by dsimp [bank];omega))))
    (word.pad (by omega) padU) xn an hw space
  exact ⟨z,boundedPath_trans move mul,out,res,fun i wi hi=>(save _ (by dsimp [bank];omega)
    (.inl (by dsimp [bank];omega))).trans (padU i wi hi),fun i lo away=>(save i lo
    (by dsimp [bank] at away ⊢;omega)).trans (frame i (by omega) (by dsimp [bank] at away ⊢;omega))⟩
end ANTLocal.Ch15.SEFProduct
