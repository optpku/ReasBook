/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch15.SEDLUnitDecomposition
import Mathlib.Tactic
@[expose] public section
noncomputable section
open scoped ENNReal
namespace ANTLocal.Ch15.SEDLUnits

/-- A surjective finite group homomorphism sends genuinely uniform
samples to uniform samples; no axiom about a source random variable. -/
theorem uniform_hom {G H : Type*} [Group G] [Group H] [Fintype G] [Fintype H]
    (f:G→*H) (surj:Function.Surjective f) :
    (PMF.uniformOfFintype G).map f=PMF.uniformOfFintype H := by
  classical
  let law:PMF H:=(PMF.uniformOfFintype G).map f
  have fiber (b:H):law b=(Fintype.card {a:G // f a=b}:ℝ≥0∞)*(Fintype.card G:ℝ≥0∞)⁻¹ := by
    dsimp [law]
    rw [PMF.map_apply,tsum_fintype]
    simp_rw [PMF.uniformOfFintype_apply,eq_comm (a:=b)]
    rw [←Finset.sum_filter,Finset.sum_const]
    simp only [nsmul_eq_mul,←Fintype.card_subtype]
  have same (b:H):law b=law 1 := by
    rw [fiber,fiber]
    congr 2
    exact Fintype.card_congr (MonoidHom.fiberEquivOfSurjective surj b 1)
  have total:=law.tsum_coe
  rw [tsum_fintype] at total
  simp_rw [same] at total
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at total
  have h:=ENNReal.eq_inv_of_mul_eq_one_left (show law 1*(Fintype.card H:ℝ≥0∞)=1 by simpa only [mul_comm] using total)
  ext b
  change law b=(PMF.uniformOfFintype H) b
  rw [same,h,PMF.uniformOfFintype_apply]

end ANTLocal.Ch15.SEDLUnits
end
