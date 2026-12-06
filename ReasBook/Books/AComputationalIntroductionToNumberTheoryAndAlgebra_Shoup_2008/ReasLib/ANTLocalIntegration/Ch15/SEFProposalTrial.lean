/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch15.SEFProposalState
import Mathlib.Tactic

/-! A complete proposed pair is tested in place: range rejection, shifted
square, zero check, full factor table, row storage, work-bank reset,
and finally an explicit branch to accept or retry. -/
@[expose] public section
noncomputable section
namespace ANTLocal.Ch15.SEFProduct
open ANTLocal.IntRAM AKS.IntProgram
open ANT.Ch4.AdaptiveDivision.StoreSafety ANT.Ch4.InverseMachine
open ANT.Ch4.TwoSquaresMachine.Timing (Occurs)
open CRT.BitRAM
open ANTLocal.SmoothRelations (Smooth)

def acceptPair (a d n y : ℕ) := a<n ∧ d<n ∧ Smooth y ((a*a%n)*d%n)
attribute [local instance] Classical.propDecidable

def finish (yes no : ℕ) : Program := [.branch .eq (.direct 4) (.constant 1) yes, jump no]

def onePairTape (pc yes no : ℕ) : Program :=
  guardPair pc (pc+16) no ++ ANTLocal.RandomIntRAM.deterministicCode (retryTrial.emit (pc+16)) ++ finish yes no

def wholeCost (w k : ℕ) := 2*(2+7*w)+retryClock w k+2

open Ch3.SignedArithmetic (accurate accurate_seq accurate_twoWay)
set_option maxHeartbeats 4000000 in
theorem retry_length (pc : ℕ) : (ANTLocal.RandomIntRAM.deterministicCode (retryTrial.emit pc)).length=374 := by
  have ck (s : Bool) : accurate (call s) := by
    apply accurate_seq (fun _ => rfl);apply accurate_seq (fun _ => rfl);exact accurate_seq (fun _ => rfl) (fun _ => rfl)
  have raw : accurate rawTrial :=
    accurate_seq (accurate_seq (ck true) (ck false)) (accurate_seq (fun _ => rfl)
      (accurate_twoWay (accurate_seq (accurate_seq (fun _ => rfl) (fun _ => rfl)) (fun _ => rfl)) (fun _ => rfl)))
  have resetOK : accurate reset := accurate_seq (fun _=>rfl) (accurate_seq (fun _=>rfl) (fun _=>rfl))
  exact accurate_seq raw resetOK pc

/-- The test returns a reusable state on either branch, and outputs the
source exponents in ascending prime order whenever a proposal succeeds. -/
theorem onePair_run (P : Program) (pc yes no n y w t f B a d : ℕ) (m : Memory)
    (loc : Placed P pc (onePairTape pc yes no)) (s : Ready n y w t f B m)
    (aw : NaturalWord m (bank w 0) (2*w) a) (dw : NaturalWord m (bank w 1) (2*w) d)
    (fitA : a<2^w) (fitD : d<2^w) (positive : 0<n) (width : 0<w) (cap : 2*n ≤ 2^w) :
    ∃ z, BoundedPath P ⟨pc,m⟩ ⟨if acceptPair a d n y then yes else no,z⟩ (wholeCost w (primeList y).length) B ∧
      Ready n y w t f B z ∧
      (acceptPair a d n y → (∀ (i : ℕ) (h : i<(primeList y).length), z (f+i)=(((a*a%n)*d%n).factorization (primeList y)[i]:ℤ)) ∧
        z (f+(primeList y).length)=1) ∧
      ∀ i, 188 ≤ i → i≠201 → (i<bank w 2 ∨ bank w 5 ≤ i) → (i<f ∨ f+(primeList y).length+1 ≤ i) → z i=m i := by
  obtain ⟨first,more⟩ := placed_append (ys:=finish yes no) loc
  obtain ⟨gate,test⟩ := placed_append (xs:=guardPair pc (pc+16) no) first
  change Placed P (pc+16) _ at test
  have raw : Occurs P (pc+16) retryTrial := fun j=>test j.val (by rw [retry_length];exact j.isLt)
  have codeLength : (guardPair pc (pc+16) no ++ ANTLocal.RandomIntRAM.deterministicCode (retryTrial.emit (pc+16))).length=390 := by
    rw [List.length_append,retry_length];rfl
  rw [codeLength] at more
  have h0 : P.getD (pc+390) .halt=.branch .eq (.direct 4) (.constant 1) yes := more 0 (by change 0<2;decide)
  have h1 : P.getD (pc+391) .halt=jump no := more 1 (by change 1<2;decide)
  obtain ⟨u,guards,fr⟩ := guardPair_run P pc (pc+16) no w a d n B m gate s.ctrl (aw.fit_narrow (by omega) fitA)
    (dw.fit_narrow (by omega) fitD) s.nw s.safe s.room
  have kept (i : ℕ) (lo : 187 ≤ i) := fr i (by dsimp [AKS.PowerRAM.cmpRemaining];omega) (by dsimp [AKS.PowerRAM.cmpA];omega)
    (by dsimp [AKS.PowerRAM.cmpB];omega)
  have su:=s.control_frame (boundedPath_final guards) kept
  by_cases inrange : a<n ∧ d<n
  · rw [if_pos inrange] at guards
    obtain ⟨z,trace,res⟩ := retryTrial_run P (pc+16) w B t f a d n y u raw su.ctrl su.tab
      (aw.transport (fun i _=>kept _ (by dsimp [bank];omega))) (dw.transport (fun i _=>kept _ (by dsimp [bank];omega)))
      su.nw positive width cap inrange.1 inrange.2 su.heap su.safe su.room
    have sz:=res.ready su (boundedPath_final trace)
    have br := branch_path h0 (m:=z) (x:=z 4) (y:=1) rfl rfl sz.safe
    have run:=boundedPath_trans guards trace
    refine ⟨z,?_,sz,fun h=>⟨res.exponents (res.accept.mpr h.2.2),res.shift (res.accept.mpr h.2.2)⟩,
      fun i lo off apart far=>(res.frame i lo off apart far).trans (kept i (by omega))⟩
    by_cases smooth : Smooth y ((a*a%n)*d%n)
    · have done := res.accept.mpr smooth
      rw [if_pos (show acceptPair a d n y from ⟨inrange.1,inrange.2,smooth⟩)]
      exact boundedPath_mono (boundedPath_trans run (by simpa [comparison,done] using br)) (by dsimp [wholeCost];omega)
    · have miss := res.reject.mpr smooth
      rw [if_neg (show ¬acceptPair a d n y from fun h=>smooth h.2.2)]
      have skip : BoundedPath P ⟨pc+390,z⟩ ⟨pc+391,z⟩ 1 B := by simpa [comparison,miss] using br
      exact boundedPath_mono (boundedPath_trans run (boundedPath_trans skip (jump_path h1 sz.safe))) (by dsimp [wholeCost];omega)
  · have rejected : ¬acceptPair a d n y := fun h=>inrange ⟨h.1,h.2.1⟩
    rw [if_neg inrange] at guards
    rw [if_neg rejected]
    exact ⟨u,boundedPath_mono guards (by dsimp [wholeCost];omega),su,fun h=>(rejected h).elim,fun i lo _ _ _=>kept i (by omega)⟩
end ANTLocal.Ch15.SEFProduct
