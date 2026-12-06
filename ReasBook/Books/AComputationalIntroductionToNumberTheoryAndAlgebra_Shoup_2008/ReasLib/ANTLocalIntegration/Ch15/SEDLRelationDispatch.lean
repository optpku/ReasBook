/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch15.SEDLArchivedRow
import Mathlib.Tactic

/-! End-to-end deterministic stage from the sampled words to either a retry
or an extended augmented matrix and its next machine address. -/
@[expose] public section
noncomputable section
namespace ANTLocal.Ch15.SEDLRowPack
open ANTLocal.IntRAM AKS.IntProgram AKS.IntProgram.Cyclic ANTLocal.SmoothRelations
open ANT.Ch4.AdaptiveDivision.StoreSafety
open ANT.Ch4.InverseMachine (boundedPath_final)
open ANT.Ch4.TwoSquaresMachine.Timing (Occurs)
open ANTLocal.Ch15.SEDLElim
open ANTLocal.Ch15.SEDLTrialMachine hiding bank
open CRT.BitRAM CRT.BinaryMerge
open ANT.Ch4.TwoSquaresMachine.Assembly ANT.Ch4.TwoSquaresMachine.Timing ANT.Ch4.ExtendedEuclid
open Classical

def trialTape (pc : ℕ) (a b c : PowerInput) : Program :=
  ANTLocal.RandomIntRAM.deterministicCode ((relationAttempt a b c).emit pc)
def stage (pc retry more done_ : ℕ) (a b c : PowerInput) : Program :=
  trialTape pc a b c ++ nextCode (pc+1552) retry more done_

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem trialTape_length (pc : ℕ) (a b c : PowerInput) : (trialTape pc a b c).length=1552 := by
  have one (job : PowerInput) (j : ℕ) : SizedBlock (job.block j) :=
    seq_sized (fun _ => rfl) (seq_sized (fun _ => rfl)
      (seq_sized (seq_sized (fun _ => rfl) exponent_core_sized) (fun _ => rfl)))
  have eval : SizedBlock (evaluateTrial a b c) := seq_sized (one a 0) (seq_sized (one b 1)
    (seq_sized (one c 2) (seq_sized (seq_sized (fun _=>rfl) (fun _=>rfl)) (seq_sized (fun _=>rfl) (fun _=>rfl)))))
  have tested : SizedBlock (relationAttempt a b c) := seq_sized eval (fun _ => rfl)
  exact tested pc

def trialSteps (w k la lb lc eu ev eqLen : ℕ) : ℕ :=
  (((powerCost w la eu+powerCost w lb ev)+powerCost w lc eqLen)+2*(7+SEFProduct.productTicks w))+scanCost w k

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1600000 in
theorem trial_then_row {P : Program} {pc B w p q y T r tab flags base a b l h H retry more done_ la lb lc eu ev eqLen : ℕ}
    [Fact p.Prime] [Fact q.Prime] (γ α : (ZMod p)ˣ) (t : SEDLUnits.Rows y → Trial p q) (i : SEDLUnits.Rows y)
    (ja jb jc : PowerInput) (m : Memory) (loc : Placed P pc (stage pc retry more done_ ja jb jc))
    (ports : PowerPorts m p w) (buffers : ProductBuffers m w) (primes : FactorBase m w B T r y (orderedPrimes y))
    (wa : ja.Ready m w B la eu γ.val (t i).1.val) (wb : jb.Ready m w B lb ev α.val (t i).2.1.val)
    (wc : jc.Ready m w B lc eqLen (t i).2.2.val q) (fit : 2*p≤2^w)
    (room : stop w≤B) (heap : BinaryHeap (stop w) m)
    (layout : TableLayout w ((primeBase y).card+1) ((primeBase y).card+2) tab flags B)
    (L : RowLayout B (primeBase y).card w r (rowBase tab w ((primeBase y).card+2) i) (flags+i.val) base a b l h)
    (E : External w H (primeBase y).card r tab base a b l h)
    (archive : Archived m B H (primeBase y).card w q r (rowBase tab w ((primeBase y).card+2) i)
      (flags+i.val) base a b l h (t i).1.val (t i).2.1.val)
    (anchor : m 258=(H:ℤ)) (heapRoom : H+255≤B) (outside : H+256≤tab)
    (endFlag : m (H+255)=((flags+((primeBase y).card+1):ℕ):ℤ))
    (pref : Prefix m w ((primeBase y).card+1) ((primeBase y).card+2) tab flags i.val (tableValue y γ α t))
    (safe : StoreBound B m) :
    let k := (primeBase y).card
    let cost := trialSteps w k la lb lc eu ev eqLen
    let val := (candidate γ α (t i)).val.val
    if Smooth y val then
      ∃ z, BoundedPath P ⟨pc,m⟩ ⟨if i.val+1=k+1 then done_ else more,z⟩ (cost+(43+80*(k+1)*(w+1))) B ∧
        Prefix z w (k+1) (k+2) tab flags (i.val+1) (tableValue y γ α t) ∧ z 258=(H:ℤ) ∧
        z (H+234)=(rowBase tab w (k+2) (i.val+1):ℤ) ∧ z (H+239)=((flags+(i.val+1):ℕ):ℤ) ∧
        ∀ j,stop w≤j → (j<r ∨ r+k≤j) → j≠H+234 → j≠H+239 → j≠flags+i.val →
        (j<rowBase tab w (k+2) i ∨ rowBase tab w (k+2) (i.val+1)≤j) → z j=m j
    else
      ∃ z, BoundedPath P ⟨pc,m⟩ ⟨retry,z⟩ (cost+1) B ∧ z 258=(H:ℤ) ∧
        Prefix z w (k+1) (k+2) tab flags i.val (tableValue y γ α t) ∧ TrialFrame m z w r k := by
  dsimp only
  have link := placed_append (xs:=trialTape pc ja jb jc) loc
  have size := trialTape_length pc ja jb jc
  have post := link.2
  rw [size] at post
  have site : Occurs P pc (relationAttempt ja jb jc) := fun j => link.1 j.val (by rw [size]; exact j.isLt)
  obtain ⟨v,trial,ok,no,raw,fr,low⟩ := relation_attempt_anchored γ α (t i) site ports buffers primes wa wb wc
    layout.width fit room heap safe
  have listSize : (orderedPrimes y).length=(primeBase y).card := by simp [orderedPrimes]
  rw [listSize] at trial raw fr
  have prefixV := pref.after_trial layout E.rowRaw fr
  have anc := (low 258 (by decide) (by decide)).trans anchor
  split
  next accepted =>
    have st := archive.after_trial E fr _ raw L.high.1
    have fHigh := E.desc
    have sep := E.descRaw
    have last : v (H+255)=((flags+((primeBase y).card+1):ℕ):ℤ) := (fr _ (by omega) (by omega)).trans endFlag
    obtain ⟨z,rest,nex,az,dst,flag,keep⟩ := accept_next γ α t i v post (ok.mpr accepted) layout L anc
      (by dsimp [stop] at fHigh; omega) heapRoom outside last st prefixV (by omega) (boundedPath_final trial)
    exact ⟨z,boundedPath_trans trial rest,nex,az,dst,flag,fun j hi avoid n1 n2 n3 far =>
      (keep j (by dsimp [stop] at hi; omega) n1 n2 n3 far).trans (fr j hi avoid)⟩
  next rejected =>
    exact ⟨v,boundedPath_trans trial (reject_retry v post (no.mpr rejected) (boundedPath_final trial)),anc,prefixV,fr⟩

end ANTLocal.Ch15.SEDLRowPack
