/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch15.SEFPhysicalAttempt
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch15.SEFBankSafety
import Mathlib.Tactic
@[expose] public section
noncomputable section
namespace ANTLocal.Ch15.SEFProposal
open ANTLocal
open ANTLocal.IntRAM (Memory)
open ANTLocal.RandomIntRAM (runSegment NoOracle)
open ANT.Ch4.TwoSquaresMachine.Timing (runSegment_of_projection)
open ANT.Ch4.AdaptiveDivision.StoreSafety (StoreBound)
open SEFFairWord (live)
open SEFProduct
attribute [local instance] Classical.propDecidable

private theorem past {P:IntRAM.Program} {s z:IntRAM.State} {t k:ℕ}
    (h:IntRAM.run P s (t+k)=some z):∃u,IntRAM.run P s t=some u:=by
  induction k generalizing z with
  | zero=>exact ⟨z,h⟩
  | succ k ih=>
    rw[Nat.add_succ,IntRAM.run]at h
    cases prev:IntRAM.run P s (t+k) with
    | none=>simp[prev]at h
    | some u=>exact ih prev

theorem projection_prefix (P:RandomIntRAM.Program) (s z:IntRAM.State) (tm T:ℕ)
    (exec:IntRAM.run (RandomIntRAM.deterministicCode P) s T=some z) {B:ℕ}
    (bounded:∀j≤T,∀u,IntRAM.run (RandomIntRAM.deterministicCode P) s j=some u→StoreBound B u.memory):
    ∀j≤T,∀u∈(runSegment P ⟨s,.running,tm⟩ j).support,StoreBound B u.core.memory:=by
  intro j hj u hu
  obtain ⟨v,hv⟩:=past (t:=j) (k:=T-j) (by simpa only[Nat.add_sub_of_le hj]using exec)
  rw[runSegment_of_projection P _ _ tm j hv,PMF.mem_support_pure_iff]at hu
  subst u;exact bounded j hj v hv
private theorem safeProjectLocated {P : RandomIntRAM.Program} {pc : ℕ} {xs : IntRAM.Program}
    (loc : Located P pc (xs.map .deterministic)) : AKS.IntProgram.Placed (RandomIntRAM.deterministicCode P) pc xs := by
  intro i hi
  have actual : P.getD (pc+i) (.deterministic .halt)=.deterministic (xs.getD i .halt) := by
    have fetch := loc i (by simpa using hi)
    simpa only [List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_eq_getElem hi,Option.map_some,Option.getD_some] using fetch
  simp only [List.getD_eq_getElem?_getD,RandomIntRAM.deterministicCode,List.getElem?_map] at actual ⊢
  cases h : P[pc+i]? with
  | none => simp [h] at actual ⊢;exact actual
  | some inst =>
    simp only [h,Option.getD_some] at actual
    subst inst;simp
def SafeTerminal (P : RandomIntRAM.Program) (s : RandomIntRAM.State) (yes no n y w t f B a d : ℕ) : Prop :=
  ∃ e ≤ wholeCost w (primeList y).length, ∃ z,
    runSegment P s e = PMF.pure (live (if acceptPair a d n y then yes else no) z (s.time+e)) ∧
    Ready n y w t f B z ∧ AcceptedRow n y a d f z ∧
    CRT.BitRAM.NaturalWord z (bank w 0) (2*w) a ∧ CRT.BitRAM.NaturalWord z (bank w 1) (2*w) d ∧
    Saved w y f s.core.memory z ∧
    ∀j≤e,∀u∈(runSegment P s j).support,StoreBound B u.core.memory
private theorem safe_terminal_at (P : RandomIntRAM.Program) (pc tm yes no n y w t f B a d : ℕ) (m : Memory)
    (loc : Located P pc ((onePairTape pc yes no).map .deterministic)) (s : Ready n y w t f B m)
    (aw : CRT.BitRAM.NaturalWord m (bank w 0) (2*w) a) (dw : CRT.BitRAM.NaturalWord m (bank w 1) (2*w) d)
    (fitA : a<2^w) (fitD : d<2^w) (positive : 0<n) (width : 0<w) (cap : 2*n ≤ 2^w) :
    SafeTerminal P (live pc m tm) yes no n y w t f B a d := by
  classical
  obtain ⟨z,⟨e,etime,exec,bounded⟩,sz,row,kept⟩ := onePair_run (RandomIntRAM.deterministicCode P) pc yes no n y w t f B a d m
    (safeProjectLocated loc) s aw dw fitA fitD positive width cap
  have dst:=s.tab.aboveF
  refine ⟨e,etime,z,runSegment_of_projection P _ _ tm e exec,sz,row,aw.transport ?_,dw.transport ?_,?_,?_⟩
  · intro i hi;apply kept _ (by dsimp [bank];omega) (by dsimp [bank];omega) (.inl (by dsimp [bank];omega)) (.inl (by dsimp [binaryStop,bank] at dst ⊢;omega))
  · intro i hi;apply kept _ (by dsimp [bank];omega) (by dsimp [bank];omega) (.inl (by dsimp [bank];omega)) (.inl (by dsimp [binaryStop,bank] at dst ⊢;omega))
  · intro i lo far
    rcases lo with ⟨h1,h2⟩|lo
    · exact kept _ (by omega) (by omega) (.inl (by dsimp [bank];omega)) far
    · exact kept _ (by dsimp [binaryStop] at lo;omega) (by dsimp [binaryStop] at lo;omega)
        (.inr (by dsimp [binaryStop,bank] at lo ⊢;omega)) far

  · exact projection_prefix P ⟨pc,m⟩ _ tm e exec bounded

attribute [local instance] Classical.propDecidable

theorem firstAttempt_safe (P : RandomIntRAM.Program) (pc tm yes no n y w t f B : ℕ) (m : Memory)
    (nonOracle : NoOracle P) (loc : Located P pc (firstTape pc yes no)) (s : Ready n y w t f B m)
    (positive : 0<n) (width : 0<w) (cap : 2*n ≤ 2^w) :
    let U:=PMF.uniformOfFintype (Fin (2^w))
    runSegment P (live pc m tm) (8*w+6) = U.bind (fun a => U.map (pairResult pc w tm m a)) ∧
    ∀ a d : Fin (2^w), SafeTerminal P (pairResult pc w tm m a d) yes no n y w t f B a.val d.val := by
  obtain ⟨draw,checking⟩ := splitLocated (xs:=pairCode pc) loc
  refine ⟨pair_law P pc w tm m nonOracle draw s.ctrl,?_⟩
  intro a d
  let u:=(sample pc (bank w 0) w tm m a).core.memory
  have ⟨su,aw⟩ := ready_sample n y w t f B pc tm 0 m a (by decide) s
  have ⟨sz,dw⟩ := ready_sample n y w t f B (pc+6) (tm+(4*w+3)) 1 u d (by decide) su
  have keep := (sample_spec (pc+6) (bank w 1) w (tm+(4*w+3)) u d (by dsimp [bank];omega)).2.1
  exact safe_terminal_at P (pc+12) _ yes no n y w t f B a.val d.val _ checking sz
    (aw.transport (fun i hi=>keep _ (by dsimp [bank];omega) (.inl (by dsimp [bank];omega)))) dw
    a.isLt d.isLt positive width cap

theorem fixedAttempt_safe (P : RandomIntRAM.Program) (pc tm yes no n y w t f B d : ℕ) (m : Memory)
    (nonOracle : NoOracle P) (loc : Located P pc (fixedTape pc yes no)) (s : Ready n y w t f B m)
    (dw : CRT.BitRAM.NaturalWord m (bank w 1) (2*w) d) (fitD : d<2^w)
    (positive : 0<n) (width : 0<w) (cap : 2*n ≤ 2^w) :
    runSegment P (live pc m tm) (4*w+3) = (PMF.uniformOfFintype (Fin (2^w))).map (sample pc (bank w 0) w tm m) ∧
    ∀ a : Fin (2^w), SafeTerminal P (sample pc (bank w 0) w tm m a) yes no n y w t f B a.val d := by
  obtain ⟨draw,checking⟩ := splitLocated (xs:=bankCode pc 190) loc
  refine ⟨bank_law P pc 190 (bank w 0) w tm m nonOracle draw (s.ctrl.bankPtr 0 (by decide)) s.ctrl.width (by dsimp [bank];omega),?_⟩
  intro a
  have ⟨sz,aw⟩ := ready_sample n y w t f B pc tm 0 m a (by decide) s
  have keep := (sample_spec pc (bank w 0) w tm m a (by dsimp [bank];omega)).2.1
  exact safe_terminal_at P (pc+6) _ yes no n y w t f B a.val d _ checking sz aw
    (dw.transport (fun i hi=>keep _ (by dsimp [bank];omega) (.inr (by dsimp [bank];omega))))
    a.isLt fitD positive width cap
end ANTLocal.Ch15.SEFProposal
end
