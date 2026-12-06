/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch15.SEDLSourceBudget
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch15.SEDLExecutable
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch15.SEFSetupDynamic
import Mathlib.Tactic

/-! Compose the actual deterministic archive prefix with the random collector.
The uniform store bound is charged to the time already elapsed on that path. -/
@[expose] public section
noncomputable section
namespace ANTLocal.Ch15.SEDLRowPack
open ANTLocal.RandomIntRAM
open ANTLocal.IntRAM (Memory inputMemory serialize bitLength)
open ANTLocal.SmoothRelations
open SEFCheckpoints
open scoped ENNReal

private theorem future_time (P : Program) (no : NoOracle P) (s : State) :
    ∀j z,z∈(runSegment P s j).support → s.time≤z.time := by
  intro j;induction j with
  | zero => intro z h;simp only [runSegment,PMF.mem_support_pure_iff] at h;subst z;exact le_rfl
  | succ j ih =>
    intro z hit
    rw [runSegment] at hit
    obtain ⟨a,ha,later⟩ := (PMF.mem_support_bind_iff ..).mp hit
    rw [SEFFairWord.one_step P no] at later
    obtain ⟨b,_,rfl⟩ := (PMF.mem_support_map_iff ..).mp later
    exact (ih a ha).trans (next_clock P b a)

theorem from_input {P : Program} {p q y : ℕ} [Fact p.Prime] [Fact q.Prime] {γ α : (ZMod p)ˣ}
    (rt : Runtime (q:=q) P γ α y) (valid : Valid q y γ α) (hy : 2≤y) (width : rt.w=p.size+1)
    (xs : List ℤ) (m : Memory) (fuel sc sd : ℕ) (t : SEDLUnits.Rows y→Trial p q)
    (held : Holding rt t 0 (SEFFairWord.live rt.pc m fuel))
    (path : ANTLocal.IntRAM.run (deterministicCode P) ⟨0,inputMemory xs⟩ fuel=some ⟨rt.pc,m⟩)
    (cost : fuel≤1000*((primeBase y).card+1)^3*(p.size+2)^3)
    (front : ∀j≤fuel,∀z,ANTLocal.IntRAM.run (deterministicCode P) ⟨0,inputMemory xs⟩ j=some z →
      ANT.Ch4.AdaptiveDivision.StoreSafety.StoreBound (sc*((serialize xs).length+j+1)^sd) z.memory)
    (paid : rt.B≤sc*((serialize xs).length+fuel+1)^sd) :
    ExpectedWithin P xs (DLAttempt γ α q)
      (100000000*(((primeBase y).card:ℝ≥0∞)^2/smoothDensity (p-1) y+((primeBase y).card:ℝ≥0∞)^3)*
        (bitLength (p:ℤ):ℝ≥0∞)^3) sc sd ∧ outcomeProbability P noOracles xs (fun o=>o=[0])=(q:ℝ≥0∞)⁻¹ := by
  let start := SEFFairWord.live rt.pc m fuel
  have first : runSegment P (initial xs) fuel=PMF.pure start := by
    simpa only [start,SEFFairWord.live,initial,Nat.zero_add] using
      ANT.Ch4.TwoSquaresMachine.Timing.runSegment_of_projection P _ _ 0 fuel path
  have lift (f : State→ℝ≥0∞) (progress : Progressing P f) : potential P f (initial xs)=potential P f start := by
    rw [roll P progress _ fuel,first,mean_pure]
  obtain ⟨safe,total,fail,clock⟩ := collector_result valid held
  refine ⟨⟨rt.no,?_,?_,?_⟩,?_⟩
  · rw [←outcome_from_input,lift _ (output_progress P _)]
    exact total
  · rw [←time_from_input,lift _ (clock_progress P rt.no)]
    rw [width] at clock
    exact clock.trans (source_budget (Fact.out : p.Prime).pos hy cost)
  · intro j z hit idx
    have initial_ (n : ℕ) : runSegment P (initial xs) n=run P noOracles xs n := by
      induction n with
      | zero=>rfl
      | succ n ih=>rw [runSegment,run,ih]
    rw [←initial_] at hit
    by_cases early : j≤fuel
    · have trace := path
      rw [show fuel=j+(fuel-j) by omega,SEFParameterSetup.setupRun_add] at trace
      cases part:ANTLocal.IntRAM.run (deterministicCode P) ⟨0,inputMemory xs⟩ j with
      | none=>simp [part] at trace
      | some u=>
        have real_ : runSegment P (initial xs) j=PMF.pure ⟨u,.running,j⟩ := by
          simpa only [initial,Nat.zero_add] using ANT.Ch4.TwoSquaresMachine.Timing.runSegment_of_projection P _ _ 0 j part
        rw [real_,PMF.mem_support_pure_iff] at hit;subst z
        exact front j early u part idx
    · rw [show j=fuel+(j-fuel) by omega,SEFProposal.segments,first,PMF.pure_bind] at hit
      have floor_ : fuel≤z.time := future_time P rt.no start _ z hit
      exact (safe _ z hit idx).trans (paid.trans (by gcongr))
  · rw [←outcome_from_input,lift _ (output_progress P _)]
    exact fail

end ANTLocal.Ch15.SEDLRowPack
