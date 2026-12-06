/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch15.SEFCompleteCollection
import Mathlib.Tactic
@[expose] public section
noncomputable section
namespace ANTLocal.Ch15.SEFCollection
open SEFCheckpoints
open scoped BigOperators ENNReal
attribute [local instance] Classical.propDecidable

theorem mean_flat {T:Type*} [Fintype T] [Nonempty T] (g:T → ℝ≥0∞):
    mean (PMF.uniformOfFintype T) g=(Fintype.card T:ℝ≥0∞)⁻¹*∑t,g t:=by
  simp only [mean,PMF.uniformOfFintype_apply,tsum_fintype,Finset.mul_sum]

theorem scalar_cancel {T:Type*} [Fintype T] [Nonempty T] (g:ℝ≥0∞):
    (Fintype.card T:ℝ≥0∞)*((Fintype.card T:ℝ≥0∞)⁻¹*g)=g:=by
  rw [←mul_assoc,ENNReal.mul_inv_cancel (by positivity) (by finiteness),one_mul]

/-- Splitting a uniform finite incidence set by its second coordinate
weights that coordinate by its fiber size. Within a fiber, it is uniform. -/
theorem split_pair {T D:Type*} [Fintype T] [Nonempty T] [Fintype D] (F:D → Type*) [ ∀ d,Fintype (F d)]
    [ ∀ d,Nonempty (F d)] (e:T≃(d:D)×F d) (g: ∀ d,F d → ℝ≥0∞):
    mean (PMF.uniformOfFintype T) (fun x=>g (e x).1 (e x).2)=
      mean ((PMF.uniformOfFintype T).map (fun x=>(e x).1)) (fun d=>mean (PMF.uniformOfFintype (F d)) (g d)):=by
  rw [mean_map,mean_flat,mean_flat]
  congr 1
  rw [e.sum_comp (fun x=>g x.1 x.2),e.sum_comp (fun x=>mean (PMF.uniformOfFintype (F x.1)) (g x.1))]
  simp only [Fintype.sum_sigma,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  apply Finset.sum_congr rfl
  intro d _
  change (∑ x:F d,g d x) = ∑ _x:F d,mean (PMF.uniformOfFintype (F d)) (g d)
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mean_flat,scalar_cancel]

/-- The reciprocal success probability of the remaining rows cancels
the size bias of the first successful pair, even for unequal fibers. -/
theorem split_inverse {T D:Type*} [Fintype T] [Nonempty T] [Fintype D] (F:D → Type*) [ ∀ d,Fintype (F d)]
    [ ∀ d,Nonempty (F d)] (e:T≃(d:D)×F d) (q:ℝ≥0∞):
    mean (PMF.uniformOfFintype T) (fun x=>q/(Fintype.card (F (e x).1):ℝ≥0∞)) =
      (Fintype.card T:ℝ≥0∞)⁻¹*((Fintype.card D:ℝ≥0∞)*q):=by
  rw [mean_flat];congr 1
  rw [e.sum_comp (fun x=>q/(Fintype.card (F x.1):ℝ≥0∞))]
  simp only [Fintype.sum_sigma,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,div_eq_mul_inv]
  have eq (d:D):(Fintype.card (F d):ℝ≥0∞)*(q*(Fintype.card (F d):ℝ≥0∞)⁻¹)=q:=by rw [mul_comm q,scalar_cancel]
  change (∑ d:D, ∑ _x:F d, q*(Fintype.card (F d):ℝ≥0∞)⁻¹)=(Fintype.card D:ℝ≥0∞)*q
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,eq]

abbrev RawShift (w n y:ℕ):= {d:Fin (2^w)//∃a:Fin (2^w),SEFProduct.acceptPair a.val d.val n y}
abbrev RawFiber (w n y:ℕ) (d:RawShift w n y):=fixedGood w n y d.val.val
instance (w n y:ℕ) (d:RawShift w n y):Nonempty (RawFiber w n y d):=by
  obtain ⟨a,ha⟩:=d.property;exact ⟨⟨a,ha⟩⟩

def fiberSplit (w n y:ℕ):(firstGood w n y)≃(d:RawShift w n y)×RawFiber w n y d where
  toFun x:=⟨⟨x.val.2,x.val.1,x.property⟩,x.val.1,x.property⟩
  invFun p:=⟨(p.2.val,p.1.val),p.2.property⟩
  left_inv _:=rfl
  right_inv _:=rfl

end ANTLocal.Ch15.SEFCollection
