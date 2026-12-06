/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch15.SEDLTrialEvaluation
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch15.SmoothRelationTrial
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.SmoothRelations
import Mathlib.Tactic

/-! Smoothness testing and exponent extraction use the candidate computed by
the three modular powers, in the same memory and on the same program. -/
@[expose] public section
namespace ANTLocal.Ch15.SEDLTrialMachine
open ANTLocal.IntRAM ANTLocal.SmoothRelations
open ANT.Ch4.AdaptiveDivision.StoreSafety ANT.Ch4.InverseMachine ANT.Ch4.ExtendedEuclid
open ANT.Ch4.TwoSquaresMachine.Assembly ANT.Ch4.TwoSquaresMachine.Timing
open AKS.IntProgram.Cyclic CRT.BitRAM CRT.BinaryMerge
open SmoothTrialDivision (FactorPorts Apart relationTrial)

def scanMoves : List (ℕ × ℕ) := [(6,239),(7,238),(8,232),(11,251),(12,252),(13,253)]
def scanCandidate : Block := seq (controlTape (copyWrites scanMoves)) relationTrial

structure FactorBase (m : Memory) (w B table row y : ℕ) (ps : List ℕ) : Prop where
  tablePtr : m 251=(table:ℤ)
  endPtr : m 252=((table+ps.length:ℕ):ℤ)
  rowPtr : m 253=(row:ℤ)
  tableHigh : stop w ≤ table
  rowHigh : stop w ≤ row
  tableFits : table+ps.length ≤ B
  rowFits : row+ps.length ≤ B
  disjoint : table+ps.length ≤ row ∨ row+ps.length ≤ table
  complete : ∀ p, p∈ps ↔ p.Prime ∧ p≤y
  nodup : ps.Nodup
  doubleFits : ∀ p∈ps, 2*p ≤ B
  primes : ∀ i<ps.length, m (table+i)=(ps.getD i 0:ℤ)

def scanCost (w k : ℕ) := 6+(((10*(2*w)+11)*(2*w+1)+7)*k+4*(2*w)+5)

theorem scan_candidate_run {P : Program} {pc w B T row y a : ℕ} {m : Memory} {ps : List ℕ}
    (site : Occurs P pc scanCandidate) (buf : ProductBuffers m w) (wide : m 232=((2*w:ℕ):ℤ))
    (base : FactorBase m w B T row y ps) (input : NaturalWord m (bank w 4) (2*w) a)
    (pos : 0<a) (room : stop w≤B) (safe : StoreBound B m) :
    ∃ z, BoundedPath P ⟨pc,m⟩ ⟨pc+43,z⟩ (scanCost w ps.length) B ∧
      (z 4=1 ↔ Smooth y a) ∧ (z 4=0 ↔ ¬ Smooth y a) ∧
      (∀ (i : ℕ) (_ : i<ps.length), z (row+i)=(a.factorization (ps.getD i 0):ℤ)) ∧
      ∀ j, 205 ≤ j → Apart (bank w 4) (bank w 3) (2*w) j →
        (j<row ∨ row+ps.length≤j) → z j=m j := by
  obtain ⟨prep,body⟩ := occurs_seq (a:=controlTape (copyWrites scanMoves)) site rfl
  let mid := snapshotMemory m scanMoves m
  have shape : ∀ p ∈ scanMoves, p.1<205 ∧ 205≤p.2 := by decide
  obtain ⟨pre,fr⟩ := snapshotCopies_run P pc 205 B scanMoves m prep shape safe
  have keep (j : ℕ) (hj : 14≤j) : mid j=m j := fr j (by simp [scanMoves]; omega)
  have ctrl : FactorPorts mid (bank w 4) (bank w 3) (2*w) T (T+ps.length) row := by
    constructor
    · simpa [mid,snapshotMemory,scanMoves] using buf.addr 4 (by decide)
    · simpa [mid,snapshotMemory,scanMoves] using buf.addr 3 (by decide)
    · simpa [mid,snapshotMemory,scanMoves] using wide
    · simpa [mid,snapshotMemory,scanMoves] using base.tablePtr
    · simpa [mid,snapshotMemory,scanMoves] using base.endPtr
    · simpa [mid,snapshotMemory,scanMoves] using base.rowPtr
  have tH := base.tableHigh
  have rH := base.rowHigh
  have bounds : bank w 4+2*w≤stop w ∧ bank w 3+2*w≤bank w 4 := by simp [bank,stop]; omega
  have apart (j : ℕ) (hj : stop w≤j) : Apart (bank w 4) (bank w 3) (2*w) j :=
    ⟨Or.inr (by omega), Or.inr (by omega)⟩
  obtain ⟨z,out,tmp,path,_,_,accept,reject,_,exps,mem⟩ :=
    SmoothTrialDivision.relationTrial_run P (pc+6) B (bank w 4) (bank w 3) (2*w) T row a y ps mid body
      (boundedPath_final pre) ctrl pos (by dsimp [bank]; omega) (by dsimp [bank]; omega)
      (by dsimp [stop] at tH; omega) (by dsimp [stop] at rH; omega)
      (by omega) (by omega) base.tableFits base.rowFits (.inr bounds.2) base.disjoint
      (fun i _ => ⟨apart _ (by omega),apart _ (by omega)⟩) base.complete base.nodup base.doubleFits
      (fun i hi => (keep _ (by dsimp [stop] at tH; omega)).trans (base.primes i hi))
      (input.transport (fun i _ => keep _ (by dsimp [bank]; omega)))
  refine ⟨z,boundedPath_trans pre path,accept,reject,?_,?_⟩
  · intro i hi
    simpa only [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi,Option.getD_some] using exps i hi
  · intro j hj ha hrow
    exact (mem _ (by omega) ha hrow).trans (keep _ (by omega))

def relationAttempt (a b c : PowerInput) : Block := seq (evaluateTrial a b c) scanCandidate

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
/-- The smoothness flag and the stored factorization exponents belong to
the mathematical candidate of this specific sampled trial. -/
theorem relation_attempt_anchored {P : Program} {pc p q w B T row y la lb lc eu ev eqLen : ℕ}
    [Fact p.Prime] [Fact q.Prime] {m : Memory} {a b c : PowerInput} {ps : List ℕ}
    (γ α : (ZMod p)ˣ) (t : Trial p q) (site : Occurs P pc (relationAttempt a b c))
    (ports : PowerPorts m p w) (buf : ProductBuffers m w) (base : FactorBase m w B T row y ps)
    (ra : a.Ready m w B la eu γ.val t.1.val) (rb : b.Ready m w B lb ev α.val t.2.1.val)
    (rc : c.Ready m w B lc eqLen t.2.2.val q) (hw : 0<w) (fit : 2*p≤2^w)
    (room : stop w≤B) (heap : BinaryHeap (stop w) m) (safe : StoreBound B m) :
    ∃ z, BoundedPath P ⟨pc,m⟩ ⟨pc+1552,z⟩
        ((((powerCost w la eu+powerCost w lb ev)+powerCost w lc eqLen)+
          2*(7+SEFProduct.productTicks w))+scanCost w ps.length) B ∧
      (z 4=1 ↔ Smooth y (candidate γ α t).val.val) ∧
      (z 4=0 ↔ ¬ Smooth y (candidate γ α t).val.val) ∧
      (∀ (i : ℕ) (_ : i<ps.length), z (row+i)=
        ((candidate γ α t).val.val.factorization (ps.getD i 0):ℤ)) ∧
      (∀ j, stop w≤j → (j<row ∨ row+ps.length≤j) → z j=m j) ∧
      ∀ j, 205≤j → j<259 → z j=m j := by
  have one (job : PowerInput) (j : ℕ) : SizedBlock (job.block j) :=
    seq_sized (fun _ => rfl) (seq_sized (fun _ => rfl)
      (seq_sized (seq_sized (fun _ => rfl) exponent_core_sized) (fun _ => rfl)))
  have sized : SizedBlock (evaluateTrial a b c) :=
    seq_sized (one a 0) (seq_sized (one b 1)
      (seq_sized (one c 2) (seq_sized (seq_sized (fun _=>rfl) (fun _=>rfl))
        (seq_sized (fun _=>rfl) (fun _=>rfl)))))
  obtain ⟨eval,scan⟩ := occurs_seq site (sized pc)
  obtain ⟨mid,run,value,_,fr⟩ := evaluate_trial_run γ.val α.val t.2.2.val eval ports buf ra rb rc hw fit room heap safe
  have low (i : ℕ) (lo : 205≤ i) (hi : i<259) : mid i=m i :=
    fr i lo (.inl (by dsimp [work]; omega)) (.inl (by dsimp [bank]; omega))
  have high (i : ℕ) (hi : stop w≤ i) : mid i=m i :=
    fr i (by dsimp [stop] at hi; omega) (.inr (by dsimp [stop,square] at *; omega))
      (.inr (by dsimp [stop,bank] at *; omega))
  have bMid : ProductBuffers mid w :=
    ⟨fun i hi => (low (235+i) (by omega) (by omega)).trans (buf.addr i hi)⟩
  have fMid : FactorBase mid w B T row y ps := {base with
    tablePtr := (low _ (by decide) (by decide)).trans base.tablePtr
    endPtr := (low _ (by decide) (by decide)).trans base.endPtr
    rowPtr := (low _ (by decide) (by decide)).trans base.rowPtr
    primes := fun i hi => (high _ (by have := base.tableHigh; omega)).trans (base.primes i hi)}
  have positive : 0 < (candidate γ α t).val.val := by
    by_contra! bad
    apply (candidate γ α t).ne_zero
    rw [← ZMod.natCast_zmod_val (candidate γ α t).val,show (candidate γ α t).val.val=0 by omega,Nat.cast_zero]
  obtain ⟨z,path,accept,reject,exps,mem⟩ := scan_candidate_run (pc:=pc+1509) scan bMid
    ((low _ (by decide) (by decide)).trans ports.wide) fMid value positive room (boundedPath_final run)
  refine ⟨z,boundedPath_trans run path,accept,reject,exps,?_,?_⟩
  · intro j hj hr
    exact (mem j (by dsimp [stop] at hj; omega)
      ⟨Or.inr (by dsimp [stop,bank] at *; omega),Or.inr (by dsimp [stop,bank] at *; omega)⟩ hr).trans (high j hj)
  · intro j lo hi
    have rH := base.rowHigh
    exact (mem j lo ⟨Or.inl (by dsimp [bank]; omega),Or.inl (by dsimp [bank]; omega)⟩
      (.inl (by dsimp [stop] at rH; omega))).trans (low j lo hi)

theorem relation_attempt_run {P : Program} {pc p q w B T row y la lb lc eu ev eqLen : ℕ}
    [Fact p.Prime] [Fact q.Prime] {m : Memory} {a b c : PowerInput} {ps : List ℕ}
    (γ α : (ZMod p)ˣ) (t : Trial p q) (site : Occurs P pc (relationAttempt a b c))
    (ports : PowerPorts m p w) (buf : ProductBuffers m w) (base : FactorBase m w B T row y ps)
    (ra : a.Ready m w B la eu γ.val t.1.val) (rb : b.Ready m w B lb ev α.val t.2.1.val)
    (rc : c.Ready m w B lc eqLen t.2.2.val q) (hw : 0<w) (fit : 2*p≤2^w)
    (room : stop w≤B) (heap : BinaryHeap (stop w) m) (safe : StoreBound B m) :
    ∃ z, BoundedPath P ⟨pc,m⟩ ⟨pc+1552,z⟩
        ((((powerCost w la eu+powerCost w lb ev)+powerCost w lc eqLen)+
          2*(7+SEFProduct.productTicks w))+scanCost w ps.length) B ∧
      (z 4=1 ↔ Smooth y (candidate γ α t).val.val) ∧
      (z 4=0 ↔ ¬ Smooth y (candidate γ α t).val.val) ∧
      (∀ (i : ℕ) (_ : i<ps.length), z (row+i)=
        ((candidate γ α t).val.val.factorization (ps.getD i 0):ℤ)) ∧
      ∀ j, stop w≤j → (j<row ∨ row+ps.length≤j) → z j=m j := by
  obtain ⟨z,path,accept,reject,vals,high,_⟩ := relation_attempt_anchored γ α t site ports buf base ra rb rc hw fit room heap safe
  exact ⟨z,path,accept,reject,vals,high⟩

end ANTLocal.Ch15.SEDLTrialMachine
