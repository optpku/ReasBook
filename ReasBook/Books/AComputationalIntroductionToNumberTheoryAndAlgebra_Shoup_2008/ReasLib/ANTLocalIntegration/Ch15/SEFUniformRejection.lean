/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch15.SEFRejectionTime
import Mathlib.Tactic
@[expose] public section
noncomputable section
open scoped ENNReal BigOperators
namespace ANTLocal.Ch15.SEFCheckpoints
attribute [local instance] Classical.propDecidable

theorem accepted_uniform {X:Type*} [Fintype X] [Nonempty X] (A:Set X) (g:X→ℝ≥0∞) [Fintype A] :
    acceptedMean (PMF.uniformOfFintype X) A g = ((Fintype.card X : ℝ≥0∞))⁻¹ * ∑ x:A, g x.val := by
  classical
  simp only [acceptedMean,mean,PMF.uniformOfFintype_apply,tsum_fintype,←Finset.mul_sum]
  congr 1
  rw [← Finset.sum_filter]
  exact Finset.sum_subtype _ (fun x=>by simp) g

theorem accepted_fraction {X:Type*} [Fintype X] [Nonempty X] (A:Set X) [Fintype A] :
    1-rejectMass (PMF.uniformOfFintype X) A = (Fintype.card A:ℝ≥0∞)/(Fintype.card X:ℝ≥0∞) := by
  let p:=PMF.uniformOfFintype X
  have h:=complementary_mass p A
  have finite:rejectMass p A≠⊤:=by
    apply ne_top_of_le_ne_top ENNReal.one_ne_top
    calc rejectMass p A ≤ acceptMass p A+rejectMass p A := le_add_self
         _ = 1 := h
  rw [←h,ENNReal.add_sub_cancel_right finite,acceptMass,accepted_uniform]
  simp [div_eq_mul_inv,mul_comm]

theorem uniform_conditional_mean {X:Type*} [Fintype X] [Nonempty X] (A:Set X) (g:X→ℝ≥0∞) [Fintype A] [Nonempty A] :
    acceptedMean (PMF.uniformOfFintype X) A g / (1-rejectMass (PMF.uniformOfFintype X) A) =
      mean (PMF.uniformOfFintype A) (fun x=>g x.val) := by
  rw [accepted_uniform,accepted_fraction]
  simp only [mean,PMF.uniformOfFintype_apply,tsum_fintype,←Finset.mul_sum]
  have x0 : (Fintype.card X:ℝ≥0∞)≠0 := by positivity
  have xt : (Fintype.card X:ℝ≥0∞)≠⊤ := by finiteness
  have a0 : (Fintype.card A:ℝ≥0∞)≠0 := by positivity
  rw [div_eq_mul_inv,div_eq_mul_inv,ENNReal.mul_inv (Or.inl a0) (Or.inl (by finiteness)),inv_inv]
  calc
    _ = (((Fintype.card X:ℝ≥0∞))⁻¹*(Fintype.card X:ℝ≥0∞))*(((Fintype.card A:ℝ≥0∞))⁻¹*∑ x:A,g x.val) := by ac_rfl
    _ = _ := by rw [ENNReal.inv_mul_cancel x0 xt,one_mul]

end ANTLocal.Ch15.SEFCheckpoints
