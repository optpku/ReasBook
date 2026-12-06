/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch15.SEDLRuntime
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch15.SEFCanonicalResult
import Mathlib.Tactic

/-! Reading a full accepted table reaches a genuine deterministic HALT in
the random program, with the encoded answer and bounded elapsed time. -/
@[expose] public section
noncomputable section
namespace ANTLocal.Ch15.SEDLRowPack
open ANTLocal.RandomIntRAM (Program State deterministicCode outputWeight)
open ANTLocal.IntRAM (outputMatches)
open ANT.Ch4.AdaptiveDivision.StoreSafety (BoundedPath)
open ANTLocal.SmoothRelations
open SEFCheckpoints
open scoped BigOperators ENNReal
open Classical

variable {P : Program} {p q y : ℕ} [Fact p.Prime] [Fact q.Prime] {γ α : (ZMod p)ˣ}
variable {rt : Runtime (q:=q) P γ α y}

structure Valid (q y : ℕ) {p : ℕ} (γ α : (ZMod p)ˣ) : Prop where
  divides : q∣p-1
  simple : ¬q^2∣p-1
  order_ : orderOf γ=q
  member : α∈Subgroup.zpowers γ
  small : y<p

def denominator (γ α : (ZMod p)ˣ) {y : ℕ} (t : SEDLUnits.Rows y → Trial p q) : ZMod q :=
  ∑i,(SEDLUnits.rowCoeffs q y (fun j=>candidate γ α (t j))) i*(t i).2.1

def exitCost (y w : ℕ) := 40000*((primeBase y).card+1)^3*(w+1)^3

theorem Holding.halt {t : SEDLUnits.Rows y → Trial p q} {s : State}
    (held : Holding rt t ((primeBase y).card+1) s) (valid : Valid q y γ α) :
    ∃ (z : ANTLocal.IntRAM.State) (out : List ℤ), BoundedPath (deterministicCode P) s.core z (exitCost y rt.w) rt.B ∧
      P.getD z.pc (.deterministic .halt)=.deterministic .halt ∧ outputMatches z.memory out ∧
      DLAttempt γ α q out ∧ (out=[0] ↔ denominator γ α t=0) := by
  let env := rt.env
  have above := env.before
  have room := env.headerRoom
  have sample := env.sample
  have stock := env.data
  have qle := Nat.le_of_dvd (show 0<p-1 by have := (Fact.out : p.Prime).two_le;omega) valid.divides
  have pf := stock.pWord
  have qf := stock.qWord
  have fit := env.fit
  have loc : s.core=⟨rt.done_,s.core.memory⟩ := by
    have h : s.core.pc=rt.done_ := by simpa using held.place
    cases e:s.core with
    | mk pc m =>rw [e] at h;simp_all
  obtain ⟨z,pc,path,lo,halt,enc,ok,fail⟩ := collect_output_located γ α valid.order_ valid.divides valid.simple
    valid.member valid.small t (fun i=>held.smooth i i.isLt) s.core.memory rt.template rt.exit env.layout
    (by omega) rt.readRoom held.rows env.extern.desc (by omega) sample (by omega)
    (held.rows.word pf sample (by omega)) (held.rows.word qf sample (by omega)) pf.low qf.low
    (by have := pf.high;omega) (by have := qf.high;omega)
    (stock.row (232,(primeBase y).card) (by exact List.Mem.head _)) (stock.row (243,_) (by simp [rowRegisters]))
    (stock.row (245,_) (by simp [rowRegisters])) (stock.row (247,_) (by simp [rowRegisters]))
    (stock.row (244,_) (by simp [rowRegisters])) held.safe
  exact ⟨⟨pc,z⟩,_,by rw [loc];exact path,rt.realHalt pc lo halt,enc,ok,fail⟩

theorem Holding.terminal {t : SEDLUnits.Rows y → Trial p q} {s : State}
    (held : Holding rt t ((primeBase y).card+1) s) (valid : Valid q y γ α) :
    ForeverSafe P rt.B s ∧ potential P clockValue s ≤ clockValue s+(exitCost y rt.w+1:ℕ) ∧
      potential P (outputWeight (DLAttempt γ α q)) s=1 ∧
      potential P (outputWeight (fun out=>out=[0])) s=(if denominator γ α t=0 then 1 else 0) := by
  classical
  obtain ⟨z,out,path,halt,enc,ok,fail⟩ := held.halt valid
  obtain ⟨k,cap,run,during⟩ := path
  have live : s=⟨s.core,.running,s.time⟩ := by cases s;cases held.active;rfl
  have end_ : ANTLocal.RandomIntRAM.runSegment P s k=PMF.pure ⟨z,.running,s.time+k⟩ := by
    conv_lhs=>rw [live]
    exact ANT.Ch4.TwoSquaresMachine.Timing.runSegment_of_projection P _ _ s.time k run
  have done_ : ANTLocal.RandomIntRAM.runSegment P s (k+1)=PMF.pure ⟨z,.done,s.time+k+1⟩ := by
    rw [ANTLocal.RandomIntRAM.runSegment,end_,PMF.pure_bind]
    simp only [ANTLocal.RandomIntRAM.step,ne_eq,not_true_eq_false,if_false,halt]
  refine ⟨?_,?_⟩
  · intro n u hit
    by_cases early : n≤k
    · exact SEFProposal.projection_prefix P _ _ s.time k run during n early u (by rwa [←live])
    · rw [show n=(k+1)+(n-(k+1)) by omega,SEFProposal.segments,done_,PMF.pure_bind,
        SEFMachine.terminal_segment,PMF.mem_support_pure_iff] at hit
      subst u;exact during k le_rfl z run
  refine ⟨?_,?_,?_⟩
  · rw [SEFMachine.terminal_cost held.active run halt (clock_progress P rt.no)]
    simp only [clockValue,Nat.cast_add,Nat.cast_one]
    exact_mod_cast (show s.time+k+1≤s.time+(exitCost y rt.w+1) by omega)
  · rw [SEFMachine.terminal_cost held.active run halt (output_progress P _)]
    simp only [outputWeight,true_and]
    exact if_pos ⟨out,enc,ok⟩
  · rw [SEFMachine.terminal_cost held.active run halt (output_progress P _)]
    have eq : outputMatches z.memory [0] ↔ denominator γ α t=0 := by
      constructor
      · intro match_
        exact fail.mp (SEFMachine.singleton_unique match_ enc)
      · intro null
        exact fail.mpr null ▸ enc
    simp only [outputWeight,true_and,exists_eq_right,eq]

end ANTLocal.Ch15.SEDLRowPack
