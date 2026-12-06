/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch15.SEFRejectionBound
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic
@[expose] public section
noncomputable section
open scoped ENNReal BigOperators
namespace ANTLocal.Ch15.SEFCheckpoints
open ANTLocal.RandomIntRAM
attribute [local instance] Classical.propDecidable

theorem mean_const {X:Type*} (p:PMF X) (c:ℝ≥0∞) : mean p (fun _=>c)=c := by
  simp only [mean,ENNReal.tsum_mul_right,p.tsum_coe,one_mul]
theorem mean_add {X:Type*} (p:PMF X) (f g:X→ℝ≥0∞) :
    mean p (fun x=>f x+g x)=mean p f+mean p g := by
  simp only [mean,mul_add,ENNReal.tsum_add]
theorem mean_scale {X:Type*} (p:PMF X) (c:ℝ≥0∞) (f:X→ℝ≥0∞) :
    mean p (fun x=>c*f x)=c*mean p f := by
  simp only [mean,←ENNReal.tsum_mul_left];congr 1;funext x;ac_rfl

def acceptedMean {X:Type*} (p:PMF X) (A:Set X) (f:X→ℝ≥0∞) :=
  mean p (fun x=>if x∈A then f x else 0)
def rejectMass {X:Type*} (p:PMF X) (A:Set X) :=
  mean p (fun x=>if x∈A then 0 else 1)

theorem split_mean {X:Type*} (p:PMF X) (A:Set X) (f:X→ℝ≥0∞) (c:ℝ≥0∞) :
    mean p (fun x=>if x∈A then f x else c)=acceptedMean p A f+rejectMass p A*c := by
  have split (x:X):(if x∈A then f x else c)=
      (if x∈A then f x else 0)+c*(if x∈A then 0 else 1) := by split <;>simp_all
  simp only [split,mean_add,mean_scale,acceptedMean,rejectMass]
  rw [mul_comm c]

/-- The actual infinite execution has the conditional continuation law.
Neither termination nor finite expected time is a premise. -/
theorem rejection_series {X:Type*} (P:Program) (p:PMF X) (A:Set X)
    (Ready:State→Prop) (g:X→ℝ≥0∞) (f:State→ℝ≥0∞) (hf:Progressing P f)
    (base:∀s,Ready s→f s=0) (certify:∀s,Ready s→Attempt P p s)
    (retry:∀s (hs:Ready s) x,x∉A→Ready ((certify s hs).finish x))
    (boundary:∀s (hs:Ready s) x,x∈A→potential P f ((certify s hs).finish x)=g x) :
    ∀s,Ready s→potential P f s=(∑'n:ℕ,(rejectMass p A)^n)*acceptedMean p A g := by
  let r:=rejectMass p A
  let b:=acceptedMean p A g
  let T:ℝ≥0∞:=∑'n:ℕ,r^n*b
  have fixed:T=b+r*T := by
    dsimp only [T]
    conv_lhs => rw [tsum_eq_zero_add' ENNReal.summable]
    simp only [pow_zero,one_mul,pow_succ]
    congr 1
    rw [←ENNReal.tsum_mul_left]
    congr 1;funext n;ac_rfl
  have upper:∀s,Ready s→potential P f s≤T := by
    refine rejection_potential_upper P p A Ready (fun _=>T) (fun _=>g) f hf ?_ certify retry ?_ ?_
    · intro s hs;rw [base s hs];exact bot_le
    · intro s hs x hx;rw [boundary s hs x hx]
    · intro s hs;rw [split_mean];exact le_of_eq fixed.symm
  have lower (n:ℕ):∀s,Ready s→(∑i∈Finset.range n,r^i*b)≤potential P f s := by
    induction n with
    | zero => simp
    | succ n ih =>
      intro s hs
      let a:=certify s hs
      rw [variable_checkpoint P hf s a.sampleTicks p a.draw a.finish a.ticks a.sample a.walk]
      have low:mean p (fun x=>if x∈A then g x else ∑i∈Finset.range n,r^i*b)≤
          mean p (fun x=>potential P f (a.finish x)) := by
        apply mean_mono;intro x;by_cases hx:x∈A
        · simp only [if_pos hx];rw [boundary s hs x hx]
        · simp only [if_neg hx];exact ih _ (retry s hs x hx)
      rw [split_mean]at low
      apply le_trans _ low
      change (∑i∈Finset.range (n+1),r^i*b)≤b+r*(∑i∈Finset.range n,r^i*b)
      rw [Finset.sum_range_succ'];simp only [pow_zero,one_mul,pow_succ,Finset.mul_sum]
      apply le_of_eq
      rw [add_comm]
      congr 1;apply Finset.sum_congr rfl;intro i hi;ac_rfl
  intro s hs
  have low:T≤potential P f s := by
    rw [show T=⨆n,∑i∈Finset.range n,r^i*b from ENNReal.tsum_eq_iSup_nat]
    exact iSup_le fun n=>lower n s hs
  have equal:potential P f s=T:=le_antisymm (upper s hs) low
  simpa only [T,ENNReal.tsum_mul_right]using equal

/-- The normalizing denominator is the one-attempt acceptance mass. -/
theorem rejection_conditional {X:Type*} (P:Program) (p:PMF X) (A:Set X)
    (Ready:State→Prop) (g:X→ℝ≥0∞) (f:State→ℝ≥0∞) (hf:Progressing P f)
    (base:∀s,Ready s→f s=0) (certify:∀s,Ready s→Attempt P p s)
    (retry:∀s (hs:Ready s) x,x∉A→Ready ((certify s hs).finish x))
    (boundary:∀s (hs:Ready s) x,x∈A→potential P f ((certify s hs).finish x)=g x) :
    ∀s,Ready s→potential P f s=acceptedMean p A g/(1-rejectMass p A) := by
  intro s hs
  rw [rejection_series P p A Ready g f hf base certify retry boundary s hs,
    ENNReal.tsum_geometric,div_eq_mul_inv,mul_comm]
end ANTLocal.Ch15.SEFCheckpoints
end
