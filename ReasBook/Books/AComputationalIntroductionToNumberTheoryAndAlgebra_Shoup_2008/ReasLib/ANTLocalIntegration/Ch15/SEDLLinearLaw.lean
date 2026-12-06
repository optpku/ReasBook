/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch15.SEDLUniformHom
import Mathlib.Tactic
@[expose] public section
noncomputable section
open scoped ENNReal BigOperators Classical
namespace ANTLocal.Ch15.SEDLUnits

theorem uniform_add_hom {G H : Type*} [AddGroup G] [AddGroup H] [Fintype G] [Fintype H]
    (f:G→+H) (surj:Function.Surjective f) :
    (PMF.uniformOfFintype G).map f=PMF.uniformOfFintype H := by
  classical
  let law:PMF H:=(PMF.uniformOfFintype G).map f
  have fiber (b:H):law b=(Fintype.card {a:G // f a=b}:ℝ≥0∞)*(Fintype.card G:ℝ≥0∞)⁻¹ := by
    dsimp [law]
    rw [PMF.map_apply,tsum_fintype]
    simp_rw [PMF.uniformOfFintype_apply,eq_comm (a:=b)]
    rw [←Finset.sum_filter,Finset.sum_const]
    simp only [nsmul_eq_mul,←Fintype.card_subtype]
  have same (b:H):law b=law 0 := by
    rw [fiber,fiber]
    congr 2
    exact Fintype.card_congr (AddMonoidHom.fiberEquivOfSurjective surj b 0)
  have total:=law.tsum_coe
  rw [tsum_fintype] at total
  simp_rw [same] at total
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at total
  have h:=ENNReal.eq_inv_of_mul_eq_one_left (show law 0*(Fintype.card H:ℝ≥0∞)=1 by simpa only [mul_comm] using total)
  ext b
  change law b=(PMF.uniformOfFintype H) b
  rw [same,h,PMF.uniformOfFintype_apply]

/-- Any nonzero Gaussian-dependence coefficient vector gives a uniform
weighted alpha exponent. The choice of coefficient vector is arbitrary. -/
theorem linear_combination_uniform {I K:Type*} [Fintype I] [Field K] [Fintype K]
    (c:I→K) (hc:c≠0) :
    (PMF.uniformOfFintype (I→K)).map (fun s=>∑i,c i*s i)=PMF.uniformOfFintype K := by
  classical
  let f:(I→K)→+K:={
    toFun:=fun s=>∑i,c i*s i
    map_zero':=by simp
    map_add':=by intro a b;simp [mul_add,Finset.sum_add_distrib]}
  have onto:Function.Surjective f:=by
    have ex:∃i,c i≠0:=by by_contra h;apply hc;funext i;simpa using (not_exists.mp h i)
    obtain ⟨i,ci⟩:=ex
    intro z
    refine ⟨Pi.single i (z/c i),?_⟩
    change (∑j,c j*(Pi.single i (z/c i):I→K) j)=z
    rw [Finset.sum_eq_single i]
    · simp only [Pi.single_eq_same]
      field_simp
    · intro j _ hj;simp [Pi.single_eq_of_ne hj]
    · simp
  exact uniform_add_hom f onto

theorem zero_probability {I:Type*} [Fintype I] (q:ℕ) [Fact q.Prime]
    (c:I→ZMod q) (hc:c≠0) :
    ((PMF.uniformOfFintype (I→ZMod q)).map (fun s=>∑i,c i*s i)) 0=(q:ℝ≥0∞)⁻¹ := by
  rw [linear_combination_uniform c hc,PMF.uniformOfFintype_apply,ZMod.card]
end ANTLocal.Ch15.SEDLUnits
end
