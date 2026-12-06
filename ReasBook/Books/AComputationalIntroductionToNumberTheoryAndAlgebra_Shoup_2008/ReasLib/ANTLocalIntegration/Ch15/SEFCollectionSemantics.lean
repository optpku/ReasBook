/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch15.SEFCollectorStages
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch15.SEFWeightedRejection
import Mathlib.Tactic
@[expose] public section
noncomputable section
namespace ANTLocal.Ch15.SEFCollection
open ANTLocal.IntRAM (Memory)
open ANTLocal.RandomIntRAM
open SEFProduct SEFCheckpoints
open scoped ENNReal
attribute [local instance] Classical.propDecidable

structure Inputs (P : Program) (pc t n y w B : ℕ) : Prop where
  ins : Installed P pc
  no : NoOracle P
  pos : 0<n
  width : 0<w
  space : 2*n≤2^w
  cap : flags t y w+rowCount y≤B

/-- One successful fixed-shift row has the exact conditional binary-root
law even though the candidate's rejection/extraction time varies. -/
theorem fixed_law {P : Program} {pc t n y w B d : ℕ} {ref : Memory} (H : List ℕ)
    (env : Inputs P pc t n y w B) (fit : d<2^w) (fresh : H.length<rowCount y)
    [Fintype (fixedGood w n y d)] [Nonempty (fixedGood w n y d)]
    (f : State→ℝ≥0∞) (progress : Progressing P f) (liveValue : ∀s:State,s.status=.running→f s=0)
    (g : Fin (2^w)→ℝ≥0∞)
    (after : ∀ x ∈ fixedGood w n y d, ∀ z,
      Holding (if H.length+1<rowCount y then fixed pc else done pc) t n y w B d (H++[x.val]) ref z →
      potential P f z=g x) :
    ∀ s,Holding (fixed pc) t n y w B d H ref s → potential P f s =
      mean (PMF.uniformOfFintype (fixedGood w n y d)) (fun x=>g x.val) := by
  choose certify facts using fun s (h : Holding (fixed pc) t n y w B d H ref s)=>
    fixedStage env.ins env.no env.pos env.width env.space fit env.cap fresh h
  intro s hs
  rw [←uniform_conditional_mean]
  apply rejection_conditional P _ _ _ g f progress (fun z h=>liveValue z h.1.active) certify _ _ s hs
  · intro z hz x wrong;simpa only [if_neg wrong] using (facts z hz x).2
  · intro z hz x good;exact after x good _ (by simpa only [if_pos good] using (facts z hz x).2)

/-- The first accepted physical pair redraws both words after each
rejection. This permits the exact biased law of the retained shift. -/
theorem first_law {P : Program} {pc t n y w B : ℕ} {ref : Memory}
    (env : Inputs P pc t n y w B) [Fintype (firstGood w n y)] [Nonempty (firstGood w n y)]
    (f : State→ℝ≥0∞) (progress : Progressing P f) (liveValue : ∀s:State,s.status=.running→f s=0)
    (g : Fin (2^w)×Fin (2^w)→ℝ≥0∞)
    (after : ∀x∈firstGood w n y, ∀z,Holding (fixed pc) t n y w B x.2.val [x.1.val] ref z→potential P f z=g x):
    ∀s, Cursor pc t n y w B 0 [] ref s→potential P f s =
      mean (PMF.uniformOfFintype (firstGood w n y)) (fun x=>g x.val) := by
  choose certify facts using fun s (h : Cursor pc t n y w B 0 [] ref s)=>
    firstStage env.ins env.no env.pos env.width env.space env.cap h
  intro s hs
  rw [←uniform_conditional_mean]
  apply rejection_conditional P _ _ _ g f progress (fun z h=>liveValue z h.active) certify _ _ s hs
  · intro z hz x wrong;simpa only [if_neg wrong] using (facts z hz x).2
  · intro z hz x good;exact after x good _ (by simpa only [if_pos good] using (facts z hz x).2)

theorem fixed_time {P : Program} {pc t n y w B d : ℕ} {ref : Memory} (H : List ℕ)
    (env : Inputs P pc t n y w B) (fit : d<2^w) (fresh : H.length<rowCount y) (R : ℝ≥0∞)
    (after : ∀x∈fixedGood w n y d,∀z,Holding (if H.length+1<rowCount y then fixed pc else done pc)
        t n y w B d (H++[x.val]) ref z→potential P clockValue z ≤clockValue z+R):
    ∀s,Holding (fixed pc) t n y w B d H ref s→potential P clockValue s≤
      clockValue s+(phaseCost false w y:ℝ≥0∞)/(1-rejectMass (PMF.uniformOfFintype (Fin (2^w))) (fixedGood w n y d))+R := by
  choose certify facts using fun s (h : Holding (fixed pc) t n y w B d H ref s)=>
    fixedStage env.ins env.no env.pos env.width env.space fit env.cap fresh h
  apply rejection_time P env.no _ _ _ _ R certify
  · intro z hz x wrong;simpa only [if_neg wrong] using (facts z hz x).2
  · intro z hz x;unfold clockValue;exact_mod_cast (facts z hz x).1
  · intro z hz x good;exact after x good _ (by simpa only [if_pos good] using (facts z hz x).2)

theorem first_time {P : Program} {pc t n y w B : ℕ} {ref : Memory}
    (env : Inputs P pc t n y w B) [Fintype (firstGood w n y)] [Nonempty (firstGood w n y)]
    (R : Fin (2^w)×Fin (2^w)→ℝ≥0∞)
    (after : ∀x∈firstGood w n y,∀ z,Holding (fixed pc) t n y w B x.2.val [x.1.val] ref z→
      potential P clockValue z≤clockValue z+R x) :
    ∀s,Cursor pc t n y w B 0 [] ref s→potential P clockValue s≤
      clockValue s+(phaseCost true w y:ℝ≥0∞)/(1-rejectMass (PMF.uniformOfFintype (Fin (2^w)×Fin (2^w))) (firstGood w n y))+
      mean (PMF.uniformOfFintype (firstGood w n y)) (fun x=>R x.val) := by
  choose certify facts using fun s (h : Cursor pc t n y w B 0 [] ref s)=>
    firstStage env.ins env.no env.pos env.width env.space env.cap h
  rw [← uniform_conditional_mean]
  apply weighted_rejection_time P env.no _ _ _ _ R certify
  · intro z hz x wrong;simpa only [if_neg wrong] using (facts z hz x).2
  · intro z hz x;unfold clockValue;exact_mod_cast (facts z hz x).1
  · intro z hz x good;exact after x good _ (by simpa only [if_pos good] using (facts z hz x).2)

end ANTLocal.Ch15.SEFCollection
