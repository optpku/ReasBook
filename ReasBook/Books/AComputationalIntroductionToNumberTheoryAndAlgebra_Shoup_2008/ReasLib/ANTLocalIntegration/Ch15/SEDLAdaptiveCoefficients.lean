/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch15.SEDLLinearLaw
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch15.SEDLAcceptedJoint
import Mathlib.Tactic
@[expose] public section
noncomputable section
open scoped ENNReal BigOperators Classical
namespace ANTLocal.Ch15.SEDLUnits

/-- The dependency may be selected after seeing every accepted smooth
candidate, provided it does not inspect the independent alpha exponents.
The resulting linear combination is still exactly uniform. -/
theorem adaptive_linear_uniform {I K A:Type*} [Fintype I] [Field K] [Fintype K]
    (c:A→I→K) (hc:∀a,∃i,c a i≠0) (p:PMF A):
    (p.bind fun a=>(PMF.uniformOfFintype (I→K)).map (fun v=>∑i,c a i*v i))=
      PMF.uniformOfFintype K := by
  have law (a:A):(PMF.uniformOfFintype (I→K)).map (fun v=>∑i,c a i*v i)=
      PMF.uniformOfFintype K := linear_combination_uniform (c a) (by
        intro h
        obtain ⟨i,hi⟩:=hc a
        exact hi (congrFun h i))
  simp only [law,PMF.bind_const]

/-- In particular the source SEDL failure probability is exactly 1/q,
not merely bounded by that value, even for a data-dependent solver. -/
theorem adaptive_failure {I A:Type*} [Fintype I] (q:ℕ) [Fact q.Prime]
    (c:A→I→ZMod q) (hc:∀a,∃i,c a i≠0) (p:PMF A):
    (p.bind fun a=>(PMF.uniformOfFintype (I→ZMod q)).map (fun v=>∑i,c a i*v i)) 0=
      (q:ℝ≥0∞)⁻¹ := by
  rw [adaptive_linear_uniform c hc p,PMF.uniformOfFintype_apply,ZMod.card]

/-- Rejection based on the candidate coordinate leaves the alpha
exponent uniform even after the full accepted candidate is observed. -/
theorem filtered_fiber_uniform {A K:Type*} [Fintype A] [Fintype K]
    [Nonempty A] [Nonempty K] (S:Set A) (hS:∃a,a∈S) (a:A) (k l:K):
    (PMF.uniformOfFintype (A×K)).filter (S×ˢSet.univ)
      (by obtain ⟨x,hx⟩:=hS;exact ⟨(x,Classical.choice inferInstance),⟨hx,Set.mem_univ _⟩,PMF.mem_support_uniformOfFintype _⟩) (a,k)=
    (PMF.uniformOfFintype (A×K)).filter (S×ˢSet.univ)
      (by obtain ⟨x,hx⟩:=hS;exact ⟨(x,Classical.choice inferInstance),⟨hx,Set.mem_univ _⟩,PMF.mem_support_uniformOfFintype _⟩) (a,l) := by
  simp only [PMF.filter_apply,Set.indicator_apply,Set.mem_prod,Set.mem_univ,and_true,PMF.uniformOfFintype_apply]

end ANTLocal.Ch15.SEDLUnits
end
