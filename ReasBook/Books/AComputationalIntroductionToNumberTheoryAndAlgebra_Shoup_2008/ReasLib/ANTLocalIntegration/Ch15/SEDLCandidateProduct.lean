/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch15.SEDLTrialProduct
import Mathlib.Tactic
/-! The two modular multiplications at the end of one discrete-log trial.
The second multiplication uses the retained third power and the first output. -/
@[expose] public section
namespace ANTLocal.Ch15.SEDLTrialMachine
open ANTLocal.IntRAM
open ANT.Ch4.AdaptiveDivision.StoreSafety ANT.Ch4.InverseMachine ANT.Ch4.ExtendedEuclid
open ANT.Ch4.TwoSquaresMachine.Assembly ANT.Ch4.TwoSquaresMachine.Timing
open AKS.IntProgram.Cyclic CRT.BitRAM CRT.BinaryMerge

def productSuffix : Block := seq (mulBlock false) (mulBlock true)

theorem ports_of_low_frame {m z : Memory} {n w : ℕ} (c : PowerPorts m n w)
    (fr : ∀ i, 205 ≤ i → i < 260+w → z i = m i) : PowerPorts z n w := by
  refine ⟨(fr _ (by decide) (by omega)).trans c.tmp, (fr _ (by decide) (by omega)).trans c.ac,
    (fr _ (by decide) (by omega)).trans c.base, (fr _ (by decide) (by omega)).trans c.sq,
    (fr _ (by decide) (by omega)).trans c.modPtr, (fr _ (by decide) (by omega)).trans c.width,
    (fr _ (by decide) (by omega)).trans c.wide, ?_, ?_, ?_, ?_⟩
  · exact (fr _ (by decide) (by change 240 < 260+w; omega)).trans c.zero
  · exact (fr _ (by decide) (by change 241 < 260+w; omega)).trans c.one
  · exact (fr _ (by decide) (by change 242 < 260+w; omega)).trans c.seed
  · exact c.modulus.transport (fun i hi => fr _ (by omega) (by omega))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
theorem product_suffix_run {P : Program} {pc n w B : ℕ} [Fact n.Prime]
    {m : Memory} (x y h : ZMod n) (site : Occurs P pc productSuffix)
    (ports : PowerPorts m n w) (buf : ProductBuffers m w)
    (wx : NaturalWord m (bank w 0) (2*w) x.val)
    (wy : NaturalWord m (bank w 1) (2*w) y.val)
    (wh : NaturalWord m (bank w 2) (2*w) h.val)
    (hw : 0 < w) (fit : 2*n ≤ 2^w) (room : stop w ≤ B)
    (heap : BinaryHeap (stop w) m) (safe : StoreBound B m) :
    ∃ out, BoundedPath P ⟨pc,m⟩ ⟨pc+306,out⟩ (2*(7+SEFProduct.productTicks w)) B ∧
      NaturalWord out (bank w 4) (2*w) ((x*y)*h).val ∧ BinaryHeap (stop w) out ∧
      ∀ i, 205 ≤ i → (i < work w ∨ work w+2*w ≤ i) →
        (i < bank w 3 ∨ bank w 4+2*w ≤ i) → out i = m i := by
  obtain ⟨first, second⟩ := occurs_seq (a := mulBlock false) site rfl
  obtain ⟨middle, firstPath, xy, heapMid, frame⟩ :=
    mul_run P pc n w B x.val y.val m false first ports buf wx wy
      (ZMod.val_lt _) (ZMod.val_lt _) (Fact.out : n.Prime).pos hw fit room heap safe
  have low (i : ℕ) (lo : 205 ≤ i) (hi : i < 260+w) : middle i = m i :=
    frame i lo (Or.inl (by dsimp [work]; omega)) (Or.inl (by dsimp [bank,dest]; omega))
  have midBuf : ProductBuffers middle w :=
    ⟨fun i hi => (low (235+i) (by omega) (by omega)).trans (buf.addr i hi)⟩
  have third : NaturalWord middle (bank w 2) (2*w) h.val :=
    wh.transport (fun i hi => frame _ (by dsimp [bank]; omega)
      (.inr (by dsimp [bank,work]; omega)) (.inl (by dsimp [bank,dest]; omega)))
  have xy' : NaturalWord middle (bank w 3) (2*w) (x*y).val := by
    simpa only [ZMod.val_mul, show dest false = 3 from rfl] using xy
  obtain ⟨out, secondPath, value, heapOut, frameOut⟩ :=
    mul_run P (pc+153) n w B (x*y).val h.val middle true second
      (ports_of_low_frame ports low) midBuf xy' third (ZMod.val_lt _) (ZMod.val_lt _)
      (Fact.out : n.Prime).pos hw fit room heapMid (boundedPath_final firstPath)
  refine ⟨out, ?_, ?_, heapOut, ?_⟩
  · simpa only [Nat.add_assoc, Nat.reduceAdd, two_mul] using boundedPath_trans firstPath secondPath
  · simpa only [ZMod.val_mul, show dest true = 4 from rfl] using value
  · intro i hi scratch outsideBanks
    have old := frame i hi scratch (by dsimp [bank,dest] at *; omega)
    exact (frameOut i hi scratch (by dsimp [bank,dest] at *; omega)).trans old

end ANTLocal.Ch15.SEDLTrialMachine
