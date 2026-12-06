/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch15.SEDLJointLaw
import Mathlib.Tactic
@[expose] public section
noncomputable section
open scoped ENNReal
namespace ANTLocal.Ch15.SEDLUnits
open ANTLocal.SmoothRelations

/-- Rejection based only on the returned value commutes with taking its
law. This preserves the full joint distribution, not only acceptance. -/
theorem map_filter {A B : Type*} (p:PMF A) (f:A→B) (S:Set B)
    (ha:∃a∈f⁻¹' S,a∈p.support) (hb:∃b∈S,b∈(p.map f).support) :
    (p.filter (f⁻¹' S) ha).map f=(p.map f).filter S hb := by
  classical
  ext b
  rw [PMF.map_apply,PMF.filter_apply]
  have mass:(∑'a, (f⁻¹' S).indicator p a)=(∑'b,S.indicator (p.map f) b) := by
    rw [←PMF.toOuterMeasure_apply,←PMF.toOuterMeasure_apply,PMF.toOuterMeasure_map_apply]
  simp_rw [PMF.filter_apply,mass]
  by_cases h:b∈S
  · rw [Set.indicator_of_mem h]
    calc
      _ = ∑'a,(if b=f a then p a else 0)*(∑'b,S.indicator (p.map f) b)⁻¹ := by
        apply tsum_congr;intro a
        by_cases eq:b=f a
        · have hs:f a∈S:=eq ▸ h
          simp [eq,Set.mem_preimage,hs]
        · simp [eq]
      _ = _ := by rw [ENNReal.tsum_mul_right,←PMF.map_apply]
  · rw [Set.indicator_of_notMem h,zero_mul]
    apply ENNReal.tsum_eq_zero.mpr
    intro a
    by_cases eq:b=f a
    · have hs:f a∉S:=eq ▸ h
      simp [eq,Set.mem_preimage,hs]
    · simp [eq]

/-- The acceptedTrial definition in the source is exactly ordinary
rejection sampling from all independent source trial variables. -/
theorem accepted_is_filter (p q : ℕ) [Fact p.Prime] [Fact q.Prime]
    (γ α:(ZMod p)ˣ) (y:ℕ)
    (h:∃t, Smooth y (candidate γ α t).val.val ∧ t∈(trialLaw p q).support) :
    acceptedTrial γ α y=(trialLaw p q).filter {t|Smooth y (candidate γ α t).val.val} h := by
  classical
  let A:Set (Trial p q):={t|Smooth y (candidate γ α t).val.val}
  letI:Nonempty A:=by obtain ⟨t,ht,_⟩:=h;exact ⟨⟨t,ht⟩⟩
  have size:(Fintype.card (Trial p q):ℝ≥0∞) ≠0:=by exact_mod_cast Fintype.card_ne_zero
  have positive:(Fintype.card A:ℝ≥0∞)≠0:=by exact_mod_cast Fintype.card_ne_zero
  ext t
  change (if t∈A then (Nat.card A:ℝ≥0∞)⁻¹ else 0)=_
  rw [PMF.filter_apply,←PMF.toOuterMeasure_apply]
  change _ = A.indicator (trialLaw p q) t*((trialLaw p q).toOuterMeasure A)⁻¹
  rw [trialLaw,PMF.toOuterMeasure_uniformOfFintype_apply]
  by_cases ht:t∈A
  · rw [if_pos ht,Set.indicator_of_mem ht,PMF.uniformOfFintype_apply,Nat.card_eq_fintype_card]
    rw [ENNReal.inv_div (Or.inl (ENNReal.natCast_ne_top _)) (Or.inr positive),div_eq_mul_inv,
      ←mul_assoc,ENNReal.inv_mul_cancel size (ENNReal.natCast_ne_top _),one_mul]
  · simp [ht]
end ANTLocal.Ch15.SEDLUnits
end
