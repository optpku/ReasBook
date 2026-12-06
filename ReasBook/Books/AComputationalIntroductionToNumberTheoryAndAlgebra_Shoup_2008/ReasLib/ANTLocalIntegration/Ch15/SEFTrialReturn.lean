/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch15.SEFGuardedTrial
import Mathlib.Tactic

/-! Finish a raw relation trial with a binary heap ready for another
draw. The six scratch-word spans are cleared, and the success flag is
saved across that clearing loop. Completed rows live above the heap. -/
@[expose] public section
namespace ANTLocal.Ch15.SEFProduct
open ANTLocal.IntRAM
open ANT.Ch4.AdaptiveDivision.StoreSafety ANT.Ch4.InverseMachine
open ANT.Ch4.TwoSquaresMachine.Assembly ANT.Ch4.TwoSquaresMachine.Timing
open ANT.Ch4.ExtendedEuclid (occurs_seq)
open CRT.BitRAM CRT.BinaryMerge
open Ch3.SignedArithmetic (accurate accurate_seq)

def setupReturn : Block := ⟨2,fun _ => [
  .deterministic (.arithmetic .add (.direct 4) (.constant 0) (.direct 201)),
  .deterministic (.arithmetic .mul (.direct 196) (.constant 6) (.direct 187))]⟩
def cleanScratch := stagedTransfer ⟨192,192,187⟩ true
def restoreFlag : Block := ⟨1,fun _ => [.deterministic (.arithmetic .add (.direct 201) (.constant 0) (.direct 4))]⟩
def reset := seq setupReturn (seq cleanScratch restoreFlag)
def retryTrial := seq rawTrial reset

private theorem reset_run (P : Program) (pc w B : ℕ) (m : Memory) (loc : Occurs P pc reset)
    (base : m 192=(bank w 2:ℤ)) (width : m 196=(w:ℤ)) (safe : StoreBound B m) (room : binaryStop w ≤ B) :
    ∃ z, BoundedPath P ⟨pc,m⟩ ⟨pc+12,z⟩ (7+36*w) B ∧ z 4=m 4 ∧
      (∀ i, bank w 2 ≤ i → i<bank w 5 → z i=0) ∧
      ∀ i, 188 ≤ i → i ≠ 201 → (i<bank w 2 ∨ bank w 5 ≤ i) → z i=m i := by
  obtain ⟨prep,next⟩ := occurs_seq (a:=setupReturn) loc rfl
  obtain ⟨clear,last⟩ := occurs_seq (a:=cleanScratch) next rfl
  have i0 : P.getD pc .halt=.arithmetic .add (.direct 4) (.constant 0) (.direct 201) := prep ⟨0,by decide⟩
  have i1 : P.getD (pc+1) .halt=.arithmetic .mul (.direct 196) (.constant 6) (.direct 187) := prep ⟨1,by decide⟩
  let a:=Function.update m 201 (m 4)
  let b:=Function.update a 187 ((6*w:ℕ):ℤ)
  have pa : BoundedPath P ⟨pc,m⟩ ⟨pc+1,a⟩ 1 B := registerWrite_path i0 (x:=m 4) (y:=0) rfl rfl (by simp [arithmetic]) rfl safe (safe 4)
  have wb : a 196=(w:ℤ) := by simpa [a] using width
  have pb : BoundedPath P ⟨pc+1,a⟩ ⟨pc+2,b⟩ 1 B := registerWrite_path i1 (congrArg some wb) (y:=6) rfl (by simp [arithmetic,mul_comm]) rfl
    (boundedPath_final pa) (by change 6*w ≤ B;dsimp [binaryStop] at room;omega)
  have rp : b 192=(bank w 2:ℤ) := by simpa [b,a] using base
  have max : bank w 2+6*w ≤ B := by dsimp [bank,binaryStop] at room ⊢;omega
  obtain ⟨c,cl,zero,fr⟩ := stagedTransfer_run P (pc+2) (bank w 2) (bank w 2) (6*w) B ⟨192,192,187⟩ b true clear
    (by decide) (by decide) (by decide) rp rp (Function.update_self ..) (by dsimp [bank];omega) (by dsimp [bank];omega)
    max max (.inl le_rfl) (boundedPath_final pb)
  have saved : c 201=m 4 := by rw [fr _ (by decide) (.inl (by dsimp [bank];omega))];simp [b,a]
  let z := Function.update c 4 (m 4)
  have op : P.getD (pc+11) .halt=.arithmetic .add (.direct 201) (.constant 0) (.direct 4) := last ⟨0,by decide⟩
  have back : BoundedPath P ⟨pc+11,c⟩ ⟨pc+12,z⟩ 1 B := registerWrite_path op (congrArg some saved) (y:=0) rfl
    (by simp [arithmetic]) rfl (boundedPath_final cl) (safe 4)
  have length : bank w 2+6*w=bank w 5 := by dsimp [bank];omega
  refine ⟨z,boundedPath_mono (boundedPath_trans pa (boundedPath_trans pb (boundedPath_trans cl back))) (by omega),
    Function.update_self ..,?_,?_⟩
  · intro i low high
    have e : i=bank w 2+(i-bank w 2) := by omega
    dsimp only [z]
    rw [Function.update_of_ne (by dsimp [bank] at low;omega : i ≠ 4)]
    simpa only [if_true,← e] using zero (i-bank w 2) (by omega)
  · intro i lo off apart
    dsimp only [z]
    rw [Function.update_of_ne (by omega : i ≠ 4),fr i (by omega) (by omega)]
    exact (Function.update_of_ne (by omega : i ≠ 187) _ _).trans (Function.update_of_ne off _ _)

def retryClock (w k : ℕ) := candidateTicks w+guardedCost w k+(7+36*w)

structure RetryOutput (n y a d w t f B : ℕ) (m z : Memory) : Prop where
  accept : z 4=1 ↔ ANTLocal.SmoothRelations.Smooth y ((a*a%n)*d%n)
  reject : z 4=0 ↔ ¬ ANTLocal.SmoothRelations.Smooth y ((a*a%n)*d%n)
  exponents : z 4=1 → ∀ (i : ℕ) (hi : i<(primeList y).length),
      z (f+i)=(((a*a%n)*d%n).factorization (primeList y)[i]:ℤ)
  shift : z 4=1 → z (f+(primeList y).length)=1
  input : Ports z w
  heap : BinaryHeap (binaryStop w) z
  table : Table z w B t f y
  frame : ∀ i, 188 ≤ i → i ≠ 201 → (i<bank w 2 ∨ bank w 5 ≤ i) →
      (i<f ∨ f+(primeList y).length+1 ≤ i) → z i=m i

set_option maxHeartbeats 4000000 in
private theorem accurateRaw : accurate rawTrial := by
  have ck (s : Bool) : accurate (call s) := by
    apply accurate_seq (fun _ => rfl);apply accurate_seq (fun _ => rfl);exact accurate_seq (fun _ => rfl) (fun _ => rfl)
  exact accurate_seq (accurate_seq (ck true) (ck false)) (accurate_seq (fun _ => rfl)
    (Ch3.SignedArithmetic.accurate_twoWay (accurate_seq (accurate_seq (fun _ => rfl) (fun _ => rfl)) (fun _ => rfl)) (fun _ => rfl)))

theorem retryTrial_run (P : Program) (pc w B t f a d n y : ℕ) (m : Memory)
    (loc : Occurs P pc retryTrial) (ctrl : Ports m w) (tables : Table m w B t f y)
    (aw : NaturalWord m (bank w 0) (2*w) a) (dw : NaturalWord m (bank w 1) (2*w) d)
    (nw : NaturalWord m (bank w 5) w n) (pos : 0<n) (width : 0<w) (cap : 2*n ≤ 2^w)
    (ar : a<n) (dr : d<n) (heap : BinaryHeap (binaryStop w) m) (safe : StoreBound B m) (room : binaryStop w ≤ B) :
    ∃ z, BoundedPath P ⟨pc,m⟩ ⟨pc+374,z⟩ (retryClock w (primeList y).length) B ∧ RetryOutput n y a d w t f B m z := by
  obtain ⟨trial,clear⟩ := occurs_seq (a:=rawTrial) loc (accurateRaw _)
  obtain ⟨u,p,ret⟩ := rawTrial_run P pc w B t f a d n y m trial ctrl tables aw dw nw pos width cap ar dr heap safe room
  have top := tables.aboveF
  have fr (i : ℕ) (lo : 187 ≤ i) (hi : i<259) := ret.frame i lo (.inl (by dsimp [bank];omega)) (.inl (by dsimp [binaryStop] at top;omega))
  obtain ⟨z,rq,v,scr,blank⟩ := reset_run P (pc+362) w B u clear ((fr 192 (by decide) (by decide)).trans (ctrl.bankPtr 2 (by decide)))
    ((fr 196 (by decide) (by decide)).trans ctrl.width) (boundedPath_final p) room
  have clean (i : ℕ) (lo : 188 ≤ i) (off : i ≠ 201) (away : i<bank w 2 ∨ bank w 5 ≤ i)
      (fout : i<f ∨ f+(primeList y).length+1 ≤ i) := (blank i lo off away).trans (ret.frame i (by omega) away fout)
  have low (i : ℕ) (lo : 188 ≤ i) (off : i ≠ 201) (hi : i<259) := clean i lo off (.inl (by dsimp [bank];omega)) (.inl (by dsimp [binaryStop] at top;omega))
  have tabfr (i : ℕ) (lo : t ≤ i) (hi : i<t+(primeList y).length) : z i=m i := by
    have ttop := tables.aboveT
    have separated := tables.apart
    apply clean i (by dsimp [binaryStop] at ttop;omega) (by dsimp [binaryStop] at ttop;omega)
      (.inr (by dsimp [bank,binaryStop] at ttop ⊢;omega)) (by omega)
  refine ⟨z,boundedPath_trans p rq,⟨by rw [v];exact ret.yes,by rw [v];exact ret.no,?_,?_,
    ⟨fun i hi => (low _ (by omega) (by omega) (by omega)).trans (ctrl.bankPtr i hi),
      (low _ (by decide) (by decide) (by decide)).trans ctrl.width,(low _ (by decide) (by decide) (by decide)).trans ctrl.wide,
      (low _ (by decide) (by decide) (by decide)).trans ctrl.zero,(low _ (by decide) (by decide) (by decide)).trans ctrl.one,
      (low _ (by decide) (by decide) (by decide)).trans ctrl.seed⟩,?_,
    ⟨(low _ (by decide) (by decide) (by decide)).trans tables.tablePtr,(low _ (by decide) (by decide) (by decide)).trans tables.tableEnd,
      (low _ (by decide) (by decide) (by decide)).trans tables.destPtr,tables.aboveT,tables.aboveF,tables.tableBound,tables.destBound,
      tables.apart,tables.primes,fun i hi => (tabfr _ (by omega) (by omega)).trans (tables.contents i hi)⟩,clean⟩⟩
  · intro yes i hi
    exact (blank _ (by dsimp [binaryStop] at top;omega) (by dsimp [binaryStop] at top;omega)
      (.inr (by dsimp [bank,binaryStop] at top ⊢;omega))).trans (ret.row (ret.yes.mp (v ▸ yes)) i hi)
  · intro yes
    exact (blank _ (by dsimp [binaryStop] at top;omega) (by dsimp [binaryStop] at top;omega)
      (.inr (by dsimp [bank,binaryStop] at top ⊢;omega))).trans (ret.shift (ret.yes.mp (v ▸ yes)))
  · intro i lo hi
    by_cases inside : bank w 2 ≤ i ∧ i<bank w 5
    · rw [scr i inside.1 inside.2];decide
    · rw [clean i (by omega) (by omega) (by omega) (.inl (by omega))]
      exact heap i lo hi
end ANTLocal.Ch15.SEFProduct
