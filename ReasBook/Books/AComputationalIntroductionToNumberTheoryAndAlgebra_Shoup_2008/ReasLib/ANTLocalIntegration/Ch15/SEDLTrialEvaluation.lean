/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch15.SEDLCandidateProduct
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch15.SEDLTrialPower
import Mathlib.Tactic
/-! Execute the three modular powers of the SEDL trial before its two modular
multiplications. Input words can have independent lengths. -/
@[expose] public section
namespace ANTLocal.Ch15.SEDLTrialMachine
open ANTLocal.IntRAM
open ANT.Ch4.AdaptiveDivision.StoreSafety ANT.Ch4.InverseMachine ANT.Ch4.ExtendedEuclid
open ANT.Ch4.TwoSquaresMachine.Assembly ANT.Ch4.TwoSquaresMachine.Timing
open AKS.IntProgram.Cyclic CRT.BitRAM CRT.BinaryMerge

structure PowerInput where
  src : Fin 259
  size : Fin 259
  exp : Fin 259
  expSize : Fin 259

/-- The source and exponent words are disjoint from the five result buffers. -/
structure PowerInput.Ready (job : PowerInput) {p : ℕ} (m : Memory)
    (w B al el : ℕ) (x : ZMod p) (e : ℕ) : Prop where
  words : ∃ a b : ℕ, AddressWord m job.src job.size w B a al x.val ∧
    AddressWord m job.exp job.expSize w B b el e ∧
    (a+al ≤ bank w 0 ∨ bank w 4+2*w ≤ a) ∧ (b+el ≤ bank w 0 ∨ bank w 4+2*w ≤ b)
  baseFits : al ≤ 2*w
  expFits : el ≤ w

private def frame (m z : Memory) (w j : ℕ) : Prop :=
  ∀ i, 205 ≤ i → outside i w → (i < bank w j ∨ bank w j+2*w ≤ i) → z i=m i

private theorem liftAddress {m z : Memory} {ptr size : Fin 259} {w B a l x j : ℕ}
    (word : AddressWord m ptr size w B a l x) (fr : frame m z w j)
    (hj : j ≤ 4) (clear : a+l ≤ bank w 0 ∨ bank w 4+2*w ≤ a) :
    AddressWord z ptr size w B a l x := by
  have reg (i : Fin 259) (hi : 205 ≤ i.val) : z i = m i :=
    fr i hi (Or.inl (by have := i.isLt; dsimp [work]; omega))
      (Or.inl (by have := i.isLt; dsimp [bank]; omega))
  refine ⟨word.ptrHigh,word.sizeHigh,(reg _ word.ptrHigh).trans word.aRead,
    (reg _ word.sizeHigh).trans word.lRead,word.big,word.fits,word.away,?_⟩
  exact word.bits.transport (fun i hi => fr _ (by have := word.big; omega)
    (by have := word.away; dsimp [outside]; omega)
    (by rcases clear with lo | high
        · left; dsimp [bank] at *; nlinarith
        · right; have := Nat.mul_le_mul_right w (show 30+2*j ≤ 30+2*4 by omega)
          dsimp [bank] at *; omega))

private theorem liftReady {job : PowerInput} {p w B al el e j : ℕ} {x : ZMod p}
    {m z : Memory} (r : job.Ready m w B al el x e) (fr : frame m z w j) (hj : j ≤ 4) :
    job.Ready z w B al el x e := by
  obtain ⟨a,b,wa,wb,ca,cb⟩ := r.words
  exact ⟨⟨a,b,liftAddress wa fr hj ca,liftAddress wb fr hj cb,ca,cb⟩,r.baseFits,r.expFits⟩

private theorem liftLow {m z : Memory} {w j : ℕ} (fr : frame m z w j) (i : ℕ)
    (lo : 205 ≤ i) (hi : i < 260+w) : z i=m i :=
  fr i lo (Or.inl (by dsimp [work]; omega))
    (Or.inl (by dsimp [bank]; nlinarith))

private theorem liftBuffers {m z : Memory} {w j : ℕ}
    (buf : ProductBuffers m w) (fr : frame m z w j) :
    ProductBuffers z w := ⟨fun i hi => (liftLow fr (235+i) (by omega) (by omega)).trans (buf.addr i hi)⟩

private theorem retainWord {m z : Memory} {w i j v : ℕ}
    (word : NaturalWord m (bank w i) (2*w) v) (hij : i < j) (fr : frame m z w j) :
    NaturalWord z (bank w i) (2*w) v := by
  have sep := Nat.mul_le_mul_right w (show 30+2*i+2 ≤ 30+2*j by omega)
  rw [Nat.add_mul] at sep
  exact word.transport (fun k hk => fr _ (by dsimp [bank]; omega)
    (Or.inr (by dsimp [bank,square]; nlinarith)) (Or.inl (by dsimp [bank]; omega)))

def PowerInput.block (job : PowerInput) (j : ℕ) : Block :=
  powerTo job.src job.size job.exp job.expSize (235+j)

private theorem jobRun {P : Program} {pc p w B al el e j : ℕ} [Fact p.Prime]
    {x : ZMod p} {m : Memory} (job : PowerInput) (hj : j < 5)
    (site : Occurs P pc (job.block j)) (ports : PowerPorts m p w) (buf : ProductBuffers m w)
    (r : job.Ready m w B al el x e) (hw : 0<w) (fit : 2*p ≤ 2^w) (room : stop w ≤ B)
    (heap : BinaryHeap (stop w) m) (safe : StoreBound B m) :
    ∃ z, BoundedPath P ⟨pc,m⟩ ⟨pc+401,z⟩ (powerCost w al el) B ∧
      NaturalWord z (bank w j) (2*w) (x^e).val ∧ BinaryHeap (stop w) z ∧ frame m z w j := by
  obtain ⟨a,b,wa,wb,_,_⟩ := r.words
  let dst : Fin 259 := ⟨235+j,by omega⟩
  have dstRoom : bank w j+2*w ≤ B := by
    have := Nat.mul_le_mul_right w (show 30+2*j ≤ 38 by omega)
    dsimp [stop,bank] at *; omega
  exact power_to_run x job.src job.size job.exp job.expSize dst site ports wa wb
    (by change 205 ≤ 235+j; omega) (buf.addr j hj)
    (by dsimp [square,bank]; nlinarith) dstRoom r.baseFits r.expFits hw room fit heap safe

private theorem blockSized (job : PowerInput) (j : ℕ) : SizedBlock (job.block j) :=
  seq_sized (fun _ => rfl) (seq_sized (fun _ => rfl)
    (seq_sized (seq_sized (fun _ => rfl) exponent_core_sized) (fun _ => rfl)))

def evaluateTrial (a b c : PowerInput) : Block :=
  seq (a.block 0) (seq (b.block 1) (seq (c.block 2) productSuffix))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1600000 in
/-- End-to-end computation of γᵘ αᵛ hᑫ from the six encoded words; no field
operation or modular exponentiation is treated as a one-step oracle. -/
theorem evaluate_trial_run {P : Program} {pc p w B la lb lc eu ev eqLen u v q : ℕ}
    [Fact p.Prime] {m : Memory} {a b c : PowerInput} (x y h : ZMod p)
    (site : Occurs P pc (evaluateTrial a b c)) (ports : PowerPorts m p w)
    (buf : ProductBuffers m w) (ra : a.Ready m w B la eu x u)
    (rb : b.Ready m w B lb ev y v) (rc : c.Ready m w B lc eqLen h q)
    (hw : 0<w) (fit : 2*p ≤ 2^w) (room : stop w ≤ B)
    (heap : BinaryHeap (stop w) m) (safe : StoreBound B m) :
    ∃ z, BoundedPath P ⟨pc,m⟩ ⟨pc+1509,z⟩
        (((powerCost w la eu+powerCost w lb ev)+powerCost w lc eqLen)+2*(7+SEFProduct.productTicks w)) B ∧
      NaturalWord z (bank w 4) (2*w) ((x^u*y^v)*h^q).val ∧ BinaryHeap (stop w) z ∧
      ∀ i, 205 ≤ i → outside i w → (i < bank w 0 ∨ bank w 4+2*w ≤ i) → z i=m i := by
  obtain ⟨s1, rest⟩ := occurs_seq site (blockSized a 0 pc)
  obtain ⟨s2, rest⟩ := occurs_seq rest (blockSized b 1 _)
  obtain ⟨s3, tail⟩ := occurs_seq rest (blockSized c 2 _)
  obtain ⟨m1,p1,z1,h1,f1⟩ := jobRun a (by decide) s1 ports buf ra hw fit room heap safe
  have ports1 := ports_of_low_frame ports (liftLow f1)
  have buf1 := liftBuffers buf f1
  obtain ⟨m2,p2,z2,h2,f2⟩ := jobRun b (by decide) s2 ports1 buf1 (liftReady rb f1 (by decide))
    hw fit room h1 (boundedPath_final p1)
  have ports2 := ports_of_low_frame ports1 (liftLow f2)
  have buf2 := liftBuffers buf1 f2
  obtain ⟨m3,p3,z3,h3,f3⟩ := jobRun c (by decide) s3 ports2 buf2
    (liftReady (liftReady rc f1 (by decide)) f2 (by decide)) hw fit room h2 (boundedPath_final p2)
  have ports3 := ports_of_low_frame ports2 (liftLow f3)
  have buf3 := liftBuffers buf2 f3
  obtain ⟨z,pp,val,hz,fp⟩ := product_suffix_run (x^u) (y^v) (h^q) tail ports3 buf3
    (retainWord (retainWord z1 (by decide) f2) (by decide) f3)
    (retainWord z2 (by decide) f3) z3 hw fit room h3 (boundedPath_final p3)
  refine ⟨z, ?_, val, hz, ?_⟩
  · simpa only [show (a.block 0).length=401 from rfl, show (b.block 1).length=401 from rfl,
        show (c.block 2).length=401 from rfl, Nat.add_assoc, Nat.reduceAdd]
      using boundedPath_trans (boundedPath_trans (boundedPath_trans p1 p2) p3) pp
  · intro i hi away keepBanks
    exact (fp i hi (by dsimp [outside,work,square] at *; omega)
      (by dsimp [bank] at *; omega)).trans ((f3 i hi away (by dsimp [bank] at *; omega)).trans
      ((f2 i hi away (by dsimp [bank] at *; omega)).trans (f1 i hi away (by dsimp [bank] at *; omega))))

end ANTLocal.Ch15.SEDLTrialMachine
