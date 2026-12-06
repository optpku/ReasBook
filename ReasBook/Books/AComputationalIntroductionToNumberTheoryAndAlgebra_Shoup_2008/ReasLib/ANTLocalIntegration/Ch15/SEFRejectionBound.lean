/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch15.SEFCheckpoints
import Mathlib.Tactic
@[expose] public section
noncomputable section
open scoped ENNReal BigOperators
namespace ANTLocal.Ch15.SEFCheckpoints
open ANTLocal.RandomIntRAM
attribute [local instance] Classical.propDecidable

/-- One complete variable-length physical attempt. Its sampling prefix
consumes at least one actual instruction; the deterministic suffix may
depend on both the machine state and the sampled value. -/
structure Attempt {X:Type*} (P:Program) (p:PMF X) (s:State) where
  sampleTicks:ℕ
  draw:X→State
  ticks:X→ℕ
  finish:X→State
  positive:0<sampleTicks
  sample:runSegment P s sampleTicks=p.map draw
  walk:∀x,runSegment P (draw x) (ticks x)=PMF.pure (finish x)

/-- Removing one entire physical attempt decreases a finite fuel bound
by at least one. The result uses monotonicity, never an assumption that
the eventual expectation is already finite. -/
theorem horizon_step {X:Type*} {P:Program} {p:PMF X} {s:State}
    (a:Attempt P p s) {f:State→ℝ≥0∞} (hf:Progressing P f) (n:ℕ) :
    mean (runSegment P s (n+1)) f ≤ mean p (fun x=>mean (runSegment P (a.finish x) n) f) := by
  have le: n+1≤a.sampleTicks+n:=by have:=a.positive;omega
  calc
    _ ≤ mean (runSegment P s (a.sampleTicks+n)) f := increasing P hf s le
    _ = mean p (fun x=>mean (runSegment P (a.draw x) n) f) := by
      rw [SEFProposal.segments,a.sample,mean_bind,mean_map]
    _ ≤ _ := by
      apply mean_mono
      intro x
      calc
        _ ≤ mean (runSegment P (a.draw x) (a.ticks x+n)) f :=
          increasing P hf _ (by omega)
        _ = _ := by rw [SEFProposal.segments,a.walk,mean_bind,mean_pure]

/-- A checkpoint supersolution bounds every finite execution first, and
only then its supremum. The boundary can be a separately verified later
stage, so accepting a relation need not halt the whole program. -/
theorem rejection_potential_upper {X:Type*} (P:Program) (p:PMF X) (A:Set X)
    (Ready:State→Prop) (V:State→ℝ≥0∞) (after:State→X→ℝ≥0∞)
    (f:State→ℝ≥0∞) (hf:Progressing P f)
    (base:∀s,Ready s→f s≤V s)
    (certify:∀s,Ready s→Attempt P p s)
    (retry:∀s (hs:Ready s) x,x∉A→Ready ((certify s hs).finish x))
    (boundary:∀s (hs:Ready s) x,x∈A→potential P f ((certify s hs).finish x)≤after s x)
    (drift:∀s (hs:Ready s),mean p (fun x=>if x∈A then after s x else V ((certify s hs).finish x))≤V s) :
    ∀s,Ready s→potential P f s≤V s := by
  have all (n:ℕ):∀s,Ready s→mean (runSegment P s n) f≤V s := by
    induction n with
    | zero => intro s hs;simpa [runSegment,mean_pure] using base s hs
    | succ n ih =>
      intro s hs
      apply (horizon_step (certify s hs) hf n).trans
      apply le_trans _ (drift s hs)
      apply mean_mono
      intro x
      by_cases good:x∈A
      · rw [if_pos good]
        exact (le_iSup (fun k=>mean (runSegment P ((certify s hs).finish x) k) f) n).trans (boundary s hs x good)
      · rw [if_neg good]
        exact ih _ (retry s hs x good)
  intro s hs
  exact iSup_le fun n=>all n s hs

end ANTLocal.Ch15.SEFCheckpoints
end
