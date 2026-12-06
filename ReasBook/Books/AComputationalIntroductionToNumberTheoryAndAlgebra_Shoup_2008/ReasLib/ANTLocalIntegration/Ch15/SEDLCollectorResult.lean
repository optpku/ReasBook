/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch15.SEDLRemainingRows
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch15.SEDLRuntimeHalt
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch15.SEDLTupleFailure
import Mathlib.Tactic

/-! From the first collector address with an empty table, the finite random
program halts with a correct answer or the registered failure tag, with
exact error 1/q and the expected trial-division and elimination costs. -/
@[expose] public section
noncomputable section
namespace ANTLocal.Ch15.SEDLRowPack
open ANTLocal.RandomIntRAM
open ANTLocal.SmoothRelations
open SEDLSampler SEFCheckpoints
open scoped ENNReal
open Classical

variable {P : Program} {p q y : ℕ} [Fact p.Prime] [Fact q.Prime] {γ α : (ZMod p)ˣ}
variable {rt : Runtime (q:=q) P γ α y}

theorem collector_safe (valid : Valid q y γ α) {t : SEDLUnits.Rows y → Trial p q}
    {i : SEDLUnits.Rows y} {s : State} (hs : Holding rt t i.val s) : ForeverSafe P rt.B s := by
  classical
  let At (z : State) := ∃i : SEDLUnits.Rows y, ∃t, Holding rt t i.val z
  have witness (z : State) (hz : At z) : ∃att : Attempt P (PMF.uniformOfFintype (Words q.size p.size)) z,
      SafeAttempt att rt.B ∧ ∀x, At (att.finish x) ∨ ForeverSafe P rt.B (att.finish x) := by
    obtain ⟨j,t',ready⟩ := hz
    obtain ⟨att,safe,next⟩ := Holding.attempt j z ready
    refine ⟨att,safe,?_⟩
    intro x
    have held := (next x).1
    by_cases good : GoodWord (q:=q) γ α y x
    · simp only [if_pos good] at held
      by_cases last : j.val+1=(primeBase y).card+1
      · rw [last] at held
        exact Or.inr (held.terminal valid).1
      · exact Or.inl ⟨⟨j.val+1,by have := j.isLt;change _<(primeBase y).card+1 at this;omega⟩,_,held⟩
    · exact Or.inl ⟨j,_,by simpa only [if_neg good] using held⟩
  choose att facts using witness
  exact checkpoints_safe P rt.B At (fun _=>Words q.size p.size) (fun _=>PMF.uniformOfFintype _) att
    (fun z hz=>(facts z hz).1) (fun z hz x _=>(facts z hz).2 x) s ⟨i,t,hs⟩

theorem collector_result (valid : Valid q y γ α) {t : SEDLUnits.Rows y → Trial p q}
    {s : State} (hs : Holding rt t 0 s) :
    ForeverSafe P rt.B s ∧ potential P (outputWeight (DLAttempt γ α q)) s=1 ∧
    potential P (outputWeight (fun out=>out=[0])) s=(q:ℝ≥0∞)⁻¹ ∧
    potential P clockValue s≤clockValue s+(((primeBase y).card+1:ℕ):ℝ≥0∞)*
      (16*(trialCost y rt.w:ℝ≥0∞)/smoothDensity (p-1) y)+(exitCost y rt.w+1:ℕ) := by
  classical
  have source (f : State→ℝ≥0∞) (prog : Progressing P f) (live : ∀z:State,z.status=.running → f z=0)
      (v : (SEDLUnits.Rows y→Trial p q)→ℝ≥0∞)
      (done_ : ∀t z,Holding rt t ((primeBase y).card+1) z → potential P f z=v t) :
      potential P f s=mean (AntStatements.Ch15.sourceSEFProductLaw ((primeBase y).card+1) (fun _=>acceptedTrial γ α y)) v := by
    simpa only [fill_full] using remaining_law f prog live v done_ ((primeBase y).card+1) 0 (by omega) t s hs
  refine ⟨collector_safe (i:=⟨0,by simp⟩) valid hs,?_,?_,?_⟩
  · rw [source _ (output_progress P _) (fun z live=>by simp [outputWeight,live]) (fun _=>1)
      (fun _ _ held=>(held.terminal valid).2.2.1)]
    exact mean_const _ 1
  · rw [source _ (output_progress P _) (fun z live=>by simp [outputWeight,live])
      (fun t=>if denominator γ α t=0 then 1 else 0) (fun _ _ held=>(held.terminal valid).2.2.2)]
    exact SEDLUnits.accepted_tuple_failure γ α y valid.divides valid.simple valid.order_ valid.member
  · exact remaining_time valid.divides valid.simple valid.order_ valid.member _
      (fun _ _ held=>(held.terminal valid).2.1) ((primeBase y).card+1) 0 (by omega) t s hs

end ANTLocal.Ch15.SEDLRowPack
