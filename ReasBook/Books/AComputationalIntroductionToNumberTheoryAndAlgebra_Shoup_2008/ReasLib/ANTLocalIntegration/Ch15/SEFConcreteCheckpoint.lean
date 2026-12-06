/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch15.SEFPhysicalAttempt
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch15.SEFRejectionBound
import Mathlib.Tactic

/-! The actual sampling and testing instructions supply the variable-time
attempts used by the rejection analysis. The returned memory retains
the archives and counters needed to continue collecting relations. -/
@[expose] public section
noncomputable section
namespace ANTLocal.Ch15.SEFProposal
open ANTLocal.IntRAM (Memory)
open ANTLocal.RandomIntRAM
open SEFFairWord (live)
open SEFProduct
open scoped ENNReal
attribute [local instance] Classical.propDecidable

theorem uniform_pair {X Y : Type*} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y] :
    (PMF.uniformOfFintype X).bind (fun x=>(PMF.uniformOfFintype Y).map (Prod.mk x))=
      PMF.uniformOfFintype (X × Y) := by
  classical
  ext p
  obtain ⟨a,b⟩:=p
  have inner (x:X) : ((PMF.uniformOfFintype Y).map (Prod.mk x)) (a,b) =
      if a=x then ((Fintype.card Y:ℝ≥0∞))⁻¹ else 0 := by
    rw [PMF.map_apply]
    by_cases eq : a=x
    · subst x;simp [PMF.uniformOfFintype_apply]
    · simp [Prod.mk.injEq,eq]
  simp only [PMF.bind_apply,inner,PMF.uniformOfFintype_apply,Fintype.card_prod,Nat.cast_mul]
  simp only [mul_ite,mul_zero,tsum_ite_eq']
  rw [ENNReal.mul_inv (Or.inl (by positivity)) (Or.inl (by finiteness))]

structure TrialEvidence (s u : State) (yes no n y w t f B a d L : ℕ) : Prop where
  pc : u.core.pc=if acceptPair a d n y then yes else no
  running : u.status=.running
  clock : u.time ≤ s.time+L
  ready : Ready n y w t f B u.core.memory
  row : AcceptedRow n y a d f u.core.memory
  root : CRT.BitRAM.NaturalWord u.core.memory (bank w 0) (2*w) a
  shift : CRT.BitRAM.NaturalWord u.core.memory (bank w 1) (2*w) d
  saved : Saved w y f s.core.memory u.core.memory

private theorem sample_keep (pc b w t : ℕ) (m : Memory) (a : Fin (2^w)) (hb:b<2) (j : ℕ)
    (h : 202 ≤ j ∧ j<259 ∨ binaryStop w ≤ j) :
    (sample pc (bank w b) w t m a).core.memory j=m j := by
  apply (sample_spec pc (bank w b) w t m a (by dsimp [bank];omega)).2.1 j
  · rcases h with h|h
    · omega
    · dsimp [binaryStop] at h;omega
  · rcases h with h|h
    · exact .inl (by dsimp [bank];omega)
    · exact .inr (by interval_cases b <;> dsimp [bank,binaryStop] at * <;>omega)

private theorem fromTerminals {X:Type*} {P:Program} {p:PMF X} {s:State} {j yes no n y w t f B:ℕ}
    {draw:X→State} {left right:X→ℕ} (pos:0<j) (drawLaw:runSegment P s j=p.map draw)
    (time:∀x,(draw x).time=s.time+j) (frame:∀ x i,(202 ≤ i ∧ i<259 ∨ binaryStop w ≤ i)→(draw x).core.memory i=s.core.memory i)
    (tails:∀x,StrongTerminal P (draw x) yes no n y w t f B (left x) (right x)) :
    ∃ att : SEFCheckpoints.Attempt P p s, ∀ x, TrialEvidence s (att.finish x) yes no n y w t f B (left x) (right x)
      (j+wholeCost w (primeList y).length) := by
  classical
  choose ticks ticklimit mem walk r row root shift saved using tails
  let final (x : X):=live (if acceptPair (left x) (right x) n y then yes else no) (mem x) ((draw x).time+ticks x)
  refine ⟨⟨j,draw,ticks,final,pos,drawLaw,walk⟩,fun x=>⟨rfl,rfl,?_,r x,row x,root x,shift x,?_⟩⟩
  · change (draw x).time + ticks x ≤ _
    rw [time x];have := ticklimit x;omega
  · intro i whereI far;exact (saved x i whereI far).trans (frame x i whereI)

theorem firstCheckpoint (P : Program) (pc tm yes no n y w t f B : ℕ) (m : Memory)
    (noOracle : NoOracle P) (loc : Located P pc (firstTape pc yes no)) (s : Ready n y w t f B m)
    (hn : 0<n) (hw : 0<w) (cap : 2*n ≤ 2^w) :
    ∃ att : SEFCheckpoints.Attempt P (PMF.uniformOfFintype (Fin (2^w) × Fin (2^w))) (live pc m tm),
      ∀ x, TrialEvidence (live pc m tm) (att.finish x) yes no n y w t f B x.1.val x.2.val
        (8*w+6+wholeCost w (primeList y).length) := by
  obtain ⟨draw,tail⟩:=firstAttempt_strong P pc tm yes no n y w t f B m noOracle loc s hn hw cap
  apply fromTerminals (draw:=fun x : Fin (2^w) × Fin (2^w)=>pairResult pc w tm m x.1 x.2) (by omega)
  · rw [draw,←uniform_pair,PMF.map_bind]
    simp only [PMF.map_comp,Function.comp_def]
  · intro x;dsimp [pairResult,sample,SEFFairWord.result,live];omega
  · intro x i hi
    exact (sample_keep (pc+6) 1 w _ _ x.2 (by decide) i hi).trans (sample_keep pc 0 w tm m x.1 (by decide) i hi)
  · exact fun x=>tail x.1 x.2

theorem fixedCheckpoint (P : Program) (pc tm yes no n y w t f B d : ℕ) (m : Memory)
    (noOracle : NoOracle P) (loc : Located P pc (fixedTape pc yes no)) (s : Ready n y w t f B m)
    (dw : CRT.BitRAM.NaturalWord m (bank w 1) (2*w) d) (fitD : d<2^w)
    (hn : 0<n) (hw : 0<w) (cap : 2*n ≤ 2^w) :
    ∃ att : SEFCheckpoints.Attempt P (PMF.uniformOfFintype (Fin (2^w))) (live pc m tm),
      ∀ a, TrialEvidence (live pc m tm) (att.finish a) yes no n y w t f B a.val d
        (4*w+3+wholeCost w (primeList y).length) := by
  obtain ⟨draw,tail⟩:=fixedAttempt_strong P pc tm yes no n y w t f B d m noOracle loc s dw fitD hn hw cap
  apply fromTerminals (draw:=sample pc (bank w 0) w tm m) (by omega) draw _ _ tail
  · intro x;dsimp [sample,SEFFairWord.result,live];omega
  · exact fun x i hi=>sample_keep pc 0 w tm m x (by decide) i hi

end ANTLocal.Ch15.SEFProposal
