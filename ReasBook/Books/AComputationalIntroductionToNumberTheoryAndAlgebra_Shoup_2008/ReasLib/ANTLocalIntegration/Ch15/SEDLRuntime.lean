/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch15.SEDLCycleCertificate
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch15.SEDLCollectionOutput
import Mathlib.Tactic

/-! The same memory template and code addresses serve every accepted prefix.
A rejected sample returns the identical prefix. -/
@[expose] public section
noncomputable section
namespace ANTLocal.Ch15.SEDLRowPack
open ANTLocal.IntRAM (Memory)
open ANTLocal.RandomIntRAM (State Program NoOracle deterministicCode)
open ANT.Ch4.AdaptiveDivision.StoreSafety (StoreBound)
open ANTLocal.SmoothRelations
open SEDLSampler SEFCheckpoints
open Classical

structure Runtime (P : Program) {p q : ℕ} [Fact p.Prime] [Fact q.Prime] (γ α : (ZMod p)ˣ) (y : ℕ) where
  B : ℕ
  H : ℕ
  w : ℕ
  r : ℕ
  tab : ℕ
  flags : ℕ
  S : ℕ
  T : ℕ
  pp : ℕ
  qp : ℕ
  g : ℕ
  a : ℕ
  gl : ℕ
  al : ℕ
  pq : ℕ
  ppGate : ℕ
  pz : ℕ
  pc : ℕ
  done_ : ℕ
  template : Memory
  env : Environment (q:=q) template B H w y r tab flags S q.size p.size T pp qp g a gl al pq ppGate pz γ α
  sites : CycleSites P pc done_ gammaJob alphaJob unitJob
  no : NoOracle P
  exit : AKS.IntProgram.Placed (deterministicCode P) done_ (finishTape done_)
  realHalt : ∀j, done_≤j → (deterministicCode P).getD j .halt=.halt →
    P.getD j (.deterministic .halt)=.deterministic .halt
  readRoom : ∀ c : SEDLUnits.Cols y, tab+c.val*(2*w)+((primeBase y).card+1)*(((primeBase y).card+2)*(2*w))+w≤B

variable {P : Program} {p q y : ℕ} [Fact p.Prime] [Fact q.Prime] {γ α : (ZMod p)ˣ}

structure Holding (rt : Runtime (q:=q) P γ α y) (t : SEDLUnits.Rows y → Trial p q) (count : ℕ) (s : State) : Prop where
  active : s.status=.running
  place : s.core.pc=(if count=(primeBase y).card+1 then rt.done_ else rt.pc)
  safe : StoreBound rt.B s.core.memory
  rows : Collecting rt.w y rt.H rt.S (q.size+(q.size+p.size)) rt.r rt.tab rt.flags count γ α t rt.template s.core.memory
  smooth : ∀j : SEDLUnits.Rows y, j.val<count → Smooth y (candidate γ α (t j)).val.val

theorem Holding.attempt {rt : Runtime (q:=q) P γ α y} {t : SEDLUnits.Rows y → Trial p q} (i : SEDLUnits.Rows y)
    (s : State) (held : Holding rt t i.val s) :
    ∃att : Attempt P (PMF.uniformOfFintype (Words q.size p.size)) s, SafeAttempt att rt.B ∧ ∀x,
      let good := GoodWord (q:=q) γ α y x
      Holding rt (updated γ α t i x) (if good then i.val+1 else i.val) (att.finish x) ∧
        (att.finish x).time≤s.time+40000*((primeBase y).card+1)*(rt.w+1)^3 := by
  classical
  rcases s with ⟨⟨pc,m⟩,status,tm⟩
  have active : status=.running := held.active
  subst status
  have fresh : i.val≠(primeBase y).card+1 := Nat.ne_of_lt i.isLt
  have place : pc=rt.pc := by simpa only [if_neg fresh] using held.place
  subst pc
  obtain ⟨att,safe,step⟩ := uniform_attempt (tm:=tm) rt.env i held.rows rt.sites rt.no held.safe
  refine ⟨att,safe,?_⟩
  intro x
  obtain ⟨live,loc,bound,store,rows⟩ := step x
  refine ⟨⟨live,?_,store,rows,?_⟩,bound⟩
  · by_cases h : GoodWord (q:=q) γ α y x <;> simpa [h,fresh] using loc
  · intro j hj
    by_cases h : GoodWord (q:=q) γ α y x
    · simp only [if_pos h] at hj
      by_cases e : j=i
      · subst j
        simpa [updated,h] using h.choose_spec
      · rw [updated,dif_pos h,Function.update_of_ne e]
        apply held.smooth
        have neq : j.val≠i.val := fun z=>e (Fin.ext z)
        omega
    · rw [updated,dif_neg h]
      exact held.smooth j (by simpa [h] using hj)

end ANTLocal.Ch15.SEDLRowPack
