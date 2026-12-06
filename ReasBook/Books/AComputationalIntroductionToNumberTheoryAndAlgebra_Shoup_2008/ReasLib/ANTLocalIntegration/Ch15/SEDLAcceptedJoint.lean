/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch15.SEDLFilterLaw
import Mathlib.Tactic
@[expose] public section
noncomputable section
open scoped ENNReal
namespace ANTLocal.Ch15.SEDLUnits
open ANTLocal.SmoothRelations

theorem smooth_one (p y:ℕ) [Fact p.Prime] : Smooth y (1:ZMod p).val := by
  rw [ZMod.val_one'' (Fact.out : p.Prime).ne_one]
  refine ⟨by decide,?_⟩
  intro d hd hdiv
  exact False.elim (hd.ne_one (Nat.dvd_one.mp hdiv))

/-- The successful-rejection law keeps the full independent uniform
alpha exponent. Smoothness filters only the candidate coordinate. -/
theorem accepted_joint (p q y:ℕ) [Fact p.Prime] [Fact q.Prime]
    (hq:q∣p-1) (hqs:¬q^2∣p-1) (γ α:(ZMod p)ˣ) (hγ:orderOf γ=q)
    (hα:α∈Subgroup.zpowers γ) :
    (acceptedTrial γ α y).map (fun t=>(candidate γ α t,t.2.1)) =
      (PMF.uniformOfFintype ((ZMod p)ˣ × ZMod q)).filter
        {x|Smooth y x.1.val.val} (by
          refine ⟨(1,0),?_,PMF.mem_support_uniformOfFintype _⟩
          exact smooth_one p y) := by
  classical
  let f:Trial p q→(ZMod p)ˣ × ZMod q:=fun t=>(candidate γ α t,t.2.1)
  let S:Set ((ZMod p)ˣ × ZMod q):={x|Smooth y x.1.val.val}
  have ha:∃t∈f⁻¹' S,t∈(trialLaw p q).support := by
    refine ⟨(0,0,1),?_,PMF.mem_support_uniformOfFintype _⟩
    change Smooth y (candidate γ α (0,0,1)).val.val
    simpa [candidate] using smooth_one p y
  have law:(trialLaw p q).map f=PMF.uniformOfFintype ((ZMod p)ˣ × ZMod q) :=
    joint_candidate_uniform p q hq hqs γ α hγ hα
  have hb:∃b∈S,b∈((trialLaw p q).map f).support := by
    rw [law]
    exact ⟨(1,0),smooth_one p y,PMF.mem_support_uniformOfFintype _⟩
  have h:((trialLaw p q).filter (f⁻¹' S) ha).map f=
      ((trialLaw p q).map f).filter S hb := map_filter (trialLaw p q) f S ha hb
  have acceptance:acceptedTrial γ α y=(trialLaw p q).filter (f⁻¹' S) ha :=
    accepted_is_filter p q γ α y ha
  rw [←acceptance] at h
  simpa only [law] using h
end ANTLocal.Ch15.SEDLUnits
end
