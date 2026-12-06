/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch15.SEFProposalTrial
import Mathlib.Tactic

/-! Connect actual fair bits to the complete relation attempt. All random
choices occur in a fixed-clock prefix; the deterministic suffix may exit
earlier on a bad range or a zero candidate. -/
@[expose] public section
noncomputable section
namespace ANTLocal.Ch15.SEFProposal
open ANTLocal
open ANTLocal.IntRAM (Memory)
open ANTLocal.RandomIntRAM (runSegment NoOracle)
open ANT.Ch4.TwoSquaresMachine.Timing (runSegment_of_projection)
open SEFFairWord (live)
open SEFProduct

def firstTape (pc yes no : ℕ) : RandomIntRAM.Program :=
  pairCode pc ++ (onePairTape (pc+12) yes no).map .deterministic
def fixedTape (pc yes no : ℕ) : RandomIntRAM.Program :=
  bankCode pc 190 ++ (onePairTape (pc+6) yes no).map .deterministic

private theorem projectLocated {P : RandomIntRAM.Program} {pc : ℕ} {xs : IntRAM.Program}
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

def AcceptedRow (n y a d f : ℕ) (z : Memory) : Prop :=
  acceptPair a d n y → (∀ (i : ℕ) (h : i<(primeList y).length), z (f+i)=(((a*a%n)*d%n).factorization (primeList y)[i]:ℤ)) ∧
   z (f+(primeList y).length)=1

attribute [local instance] Classical.propDecidable

def Terminal (P : RandomIntRAM.Program) (s : RandomIntRAM.State) (yes no n y w t f B a d : ℕ) : Prop :=
  ∃ e ≤ wholeCost w (primeList y).length, ∃ z,
    runSegment P s e = PMF.pure (live (if acceptPair a d n y then yes else no) z (s.time+e)) ∧
    Ready n y w t f B z ∧ AcceptedRow n y a d f z ∧
    CRT.BitRAM.NaturalWord z (bank w 0) (2*w) a ∧ CRT.BitRAM.NaturalWord z (bank w 1) (2*w) d ∧
    ∀ i, binaryStop w ≤ i → (i<f ∨ f+(primeList y).length+1 ≤ i) → z i=s.core.memory i

/-- Collection state consists of its dedicated controls and all previously archived rows. -/
def Saved (w y f : ℕ) (u z : Memory) : Prop :=
  ∀ i, (202 ≤ i ∧ i<259 ∨ binaryStop w ≤ i) → (i<f ∨ f+(primeList y).length+1 ≤ i) → z i=u i

def StrongTerminal (P : RandomIntRAM.Program) (s : RandomIntRAM.State) (yes no n y w t f B a d : ℕ) : Prop :=
  ∃ e ≤ wholeCost w (primeList y).length, ∃ z,
    runSegment P s e = PMF.pure (live (if acceptPair a d n y then yes else no) z (s.time+e)) ∧
    Ready n y w t f B z ∧ AcceptedRow n y a d f z ∧
    CRT.BitRAM.NaturalWord z (bank w 0) (2*w) a ∧ CRT.BitRAM.NaturalWord z (bank w 1) (2*w) d ∧
    Saved w y f s.core.memory z

theorem StrongTerminal.terminal {P s yes no n y w t f B a d} (h : StrongTerminal P s yes no n y w t f B a d) :
    Terminal P s yes no n y w t f B a d := by
  obtain ⟨e,et,z,run,ready,row,aw,dw,saved⟩:=h
  exact ⟨e,et,z,run,ready,row,aw,dw,fun i hi=>saved i (.inr hi)⟩

private theorem terminal_at (P : RandomIntRAM.Program) (pc tm yes no n y w t f B a d : ℕ) (m : Memory)
    (loc : Located P pc ((onePairTape pc yes no).map .deterministic)) (s : Ready n y w t f B m)
    (aw : CRT.BitRAM.NaturalWord m (bank w 0) (2*w) a) (dw : CRT.BitRAM.NaturalWord m (bank w 1) (2*w) d)
    (fitA : a<2^w) (fitD : d<2^w) (positive : 0<n) (width : 0<w) (cap : 2*n ≤ 2^w) :
    StrongTerminal P (live pc m tm) yes no n y w t f B a d := by
  classical
  obtain ⟨z,⟨e,etime,exec,_⟩,sz,row,kept⟩ := onePair_run (RandomIntRAM.deterministicCode P) pc yes no n y w t f B a d m
    (projectLocated loc) s aw dw fitA fitD positive width cap
  have dst:=s.tab.aboveF
  refine ⟨e,etime,z,runSegment_of_projection P _ _ tm e exec,sz,row,aw.transport ?_,dw.transport ?_,?_⟩
  · intro i hi;apply kept _ (by dsimp [bank];omega) (by dsimp [bank];omega) (.inl (by dsimp [bank];omega)) (.inl (by dsimp [binaryStop,bank] at dst ⊢;omega))
  · intro i hi;apply kept _ (by dsimp [bank];omega) (by dsimp [bank];omega) (.inl (by dsimp [bank];omega)) (.inl (by dsimp [binaryStop,bank] at dst ⊢;omega))
  · intro i lo far
    rcases lo with ⟨h1,h2⟩|lo
    · exact kept _ (by omega) (by omega) (.inl (by dsimp [bank];omega)) far
    · exact kept _ (by dsimp [binaryStop] at lo;omega) (by dsimp [binaryStop] at lo;omega)
        (.inr (by dsimp [binaryStop,bank] at lo ⊢;omega)) far

attribute [local instance] Classical.propDecidable

theorem firstAttempt_strong (P : RandomIntRAM.Program) (pc tm yes no n y w t f B : ℕ) (m : Memory)
    (nonOracle : NoOracle P) (loc : Located P pc (firstTape pc yes no)) (s : Ready n y w t f B m)
    (positive : 0<n) (width : 0<w) (cap : 2*n ≤ 2^w) :
    let U:=PMF.uniformOfFintype (Fin (2^w))
    runSegment P (live pc m tm) (8*w+6) = U.bind (fun a => U.map (pairResult pc w tm m a)) ∧
    ∀ a d : Fin (2^w), StrongTerminal P (pairResult pc w tm m a d) yes no n y w t f B a.val d.val := by
  obtain ⟨draw,checking⟩ := splitLocated (xs:=pairCode pc) loc
  refine ⟨pair_law P pc w tm m nonOracle draw s.ctrl,?_⟩
  intro a d
  let u:=(sample pc (bank w 0) w tm m a).core.memory
  have ⟨su,aw⟩ := ready_sample n y w t f B pc tm 0 m a (by decide) s
  have ⟨sz,dw⟩ := ready_sample n y w t f B (pc+6) (tm+(4*w+3)) 1 u d (by decide) su
  have keep := (sample_spec (pc+6) (bank w 1) w (tm+(4*w+3)) u d (by dsimp [bank];omega)).2.1
  exact terminal_at P (pc+12) _ yes no n y w t f B a.val d.val _ checking sz
    (aw.transport (fun i hi=>keep _ (by dsimp [bank];omega) (.inl (by dsimp [bank];omega)))) dw
    a.isLt d.isLt positive width cap

theorem fixedAttempt_strong (P : RandomIntRAM.Program) (pc tm yes no n y w t f B d : ℕ) (m : Memory)
    (nonOracle : NoOracle P) (loc : Located P pc (fixedTape pc yes no)) (s : Ready n y w t f B m)
    (dw : CRT.BitRAM.NaturalWord m (bank w 1) (2*w) d) (fitD : d<2^w)
    (positive : 0<n) (width : 0<w) (cap : 2*n ≤ 2^w) :
    runSegment P (live pc m tm) (4*w+3) = (PMF.uniformOfFintype (Fin (2^w))).map (sample pc (bank w 0) w tm m) ∧
    ∀ a : Fin (2^w), StrongTerminal P (sample pc (bank w 0) w tm m a) yes no n y w t f B a.val d := by
  obtain ⟨draw,checking⟩ := splitLocated (xs:=bankCode pc 190) loc
  refine ⟨bank_law P pc 190 (bank w 0) w tm m nonOracle draw (s.ctrl.bankPtr 0 (by decide)) s.ctrl.width (by dsimp [bank];omega),?_⟩
  intro a
  have ⟨sz,aw⟩ := ready_sample n y w t f B pc tm 0 m a (by decide) s
  have keep := (sample_spec pc (bank w 0) w tm m a (by dsimp [bank];omega)).2.1
  exact terminal_at P (pc+6) _ yes no n y w t f B a.val d _ checking sz aw
    (dw.transport (fun i hi=>keep _ (by dsimp [bank];omega) (.inr (by dsimp [bank];omega))))
    a.isLt fitD positive width cap
theorem firstAttempt_law (P : RandomIntRAM.Program) (pc tm yes no n y w t f B : ℕ) (m : Memory)
    (nonOracle : NoOracle P) (loc : Located P pc (firstTape pc yes no)) (s : Ready n y w t f B m)
    (positive : 0<n) (width : 0<w) (cap : 2*n ≤ 2^w) :
    let U:=PMF.uniformOfFintype (Fin (2^w))
    runSegment P (live pc m tm) (8*w+6) = U.bind (fun a => U.map (pairResult pc w tm m a)) ∧
    ∀ a d : Fin (2^w), Terminal P (pairResult pc w tm m a d) yes no n y w t f B a.val d.val := by
  have h:=firstAttempt_strong P pc tm yes no n y w t f B m nonOracle loc s positive width cap
  exact ⟨h.1,fun a d=>(h.2 a d).terminal⟩

theorem fixedAttempt_law (P : RandomIntRAM.Program) (pc tm yes no n y w t f B d : ℕ) (m : Memory)
    (nonOracle : NoOracle P) (loc : Located P pc (fixedTape pc yes no)) (s : Ready n y w t f B m)
    (dw : CRT.BitRAM.NaturalWord m (bank w 1) (2*w) d) (fitD : d<2^w)
    (positive : 0<n) (width : 0<w) (cap : 2*n ≤ 2^w) :
    runSegment P (live pc m tm) (4*w+3) = (PMF.uniformOfFintype (Fin (2^w))).map (sample pc (bank w 0) w tm m) ∧
    ∀ a : Fin (2^w), Terminal P (sample pc (bank w 0) w tm m a) yes no n y w t f B a.val d := by
  have h:=fixedAttempt_strong P pc tm yes no n y w t f B d m nonOracle loc s dw fitD positive width cap
  exact ⟨h.1,fun a=>(h.2 a).terminal⟩

end ANTLocal.Ch15.SEFProposal
