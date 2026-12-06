/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch15.SEFRejectionLaw
import Mathlib.Tactic
@[expose] public section
noncomputable section
open scoped ENNReal BigOperators
namespace ANTLocal.Ch15.SEFCheckpoints
open ANTLocal.RandomIntRAM
attribute [local instance] Classical.propDecidable

def acceptMass {X:Type*} (p:PMF X) (A:Set X):ℝ≥0∞:=acceptedMean p A (fun _=>1)

theorem complementary_mass {X:Type*} (p:PMF X) (A:Set X):
    acceptMass p A+rejectMass p A=1 := by
  rw [acceptMass,acceptedMean,rejectMass,←mean_add]
  have split (x:X):(if x∈A then (1:ℝ≥0∞) else 0)+(if x∈A then 0 else 1)=1:=by split <;>simp_all
  simp only [split,mean_const]

theorem accepted_const {X:Type*} (p:PMF X) (A:Set X) (c:ℝ≥0∞):
    acceptedMean p A (fun _=>c)=acceptMass p A*c := by
  have split (x:X):(if x∈A then c else 0)=c*(if x∈A then 1 else 0):=by split <;>simp_all
  simp only [acceptedMean,split,mean_scale,acceptMass]
  rw [mul_comm c]

def clockValue (s:State):ℝ≥0∞:=s.time

theorem next_clock (P:Program) (b:Fin 2) (s:State):
    s.time≤(SEFFairWord.next P b s).time := by
  unfold SEFFairWord.next
  split
  · rfl
  · split
    · simp
    · split <;>simp [fault]
    · split <;>simp [fault]
    · simp [fault]

theorem clock_progress (P:Program) (no:NoOracle P):Progressing P clockValue := by
  intro s
  rw [SEFFairWord.one_step P no s,mean_map]
  calc
    clockValue s=mean (PMF.uniformOfFintype (Fin 2)) (fun _=>clockValue s):=(mean_const ..).symm
    _ ≤ _ := mean_mono _ fun b=>by
      unfold clockValue
      exact_mod_cast next_clock P b s

theorem time_from_input (P:Program) (input:List ℤ):
    potential P clockValue (initial input)=expectedTime P noOracles input := by
  have init (n:ℕ):runSegment P (initial input) n=run P noOracles input n:=by
    induction n with
    | zero => rfl
    | succ n ih => rw [runSegment,run,ih]
  simp only [potential,init,mean,expectedTime,clockValue]

/-- Real variable-length attempts cost at most L each. An accepted
branch then has expected remaining cost at most H. The complete actual
execution costs at most L divided by acceptance probability, plus H. -/
theorem rejection_time {X:Type*} (P:Program) (no:NoOracle P) (p:PMF X) (A:Set X)
    (Ready:State→Prop) (L H:ℝ≥0∞) (certify:∀s,Ready s→Attempt P p s)
    (retry:∀s (hs:Ready s) x,x∉A→Ready ((certify s hs).finish x))
    (ticks:∀s (hs:Ready s) x,clockValue ((certify s hs).finish x)≤clockValue s+L)
    (boundary:∀s (hs:Ready s) x,x∈A→potential P clockValue ((certify s hs).finish x)≤clockValue ((certify s hs).finish x)+H):
    ∀s,Ready s→potential P clockValue s≤clockValue s+L/(1-rejectMass p A)+H := by
  let r:=rejectMass p A
  let T:ℝ≥0∞:=∑'n:ℕ,r^n*L
  have fixed:T=L+r*T:=by
    dsimp only [T]
    conv_lhs => rw [tsum_eq_zero_add' ENNReal.summable]
    simp only [pow_zero,one_mul,pow_succ]
    congr 1
    rw [←ENNReal.tsum_mul_left]
    congr 1;funext n;ac_rfl
  have upper:∀s,Ready s→potential P clockValue s≤clockValue s+(T+H):=by
    refine rejection_potential_upper P p A Ready (fun s=>clockValue s+(T+H))
      (fun s _=>clockValue s+L+H) clockValue (clock_progress P no) ?_ certify retry ?_ ?_
    · intro s hs;exact le_self_add
    · intro s hs x hx;exact (boundary s hs x hx).trans (add_le_add (ticks s hs x) le_rfl)
    · intro s hs
      calc
        _ ≤ mean p (fun x=>(clockValue s+L)+(if x∈A then H else T+H)):=by
          apply mean_mono;intro x;split
          · exact le_rfl
          · exact add_le_add (ticks s hs x) le_rfl
        _ = clockValue s+L+(acceptMass p A*H+r*(T+H)):=by
          rw [mean_add,mean_const,split_mean,accepted_const]
        _ = clockValue s+(T+H):=by
          rw [mul_add]
          calc
            _ = clockValue s+((L+r*T)+(acceptMass p A+r)*H):=by ring
            _ = _:=by rw [←fixed,complementary_mass p A,one_mul]
  intro s hs
  have series:T=L/(1-r):=by dsimp only [T];rw [ENNReal.tsum_mul_right,ENNReal.tsum_geometric,div_eq_mul_inv,mul_comm]
  simpa only [series,add_assoc]using upper s hs
end ANTLocal.Ch15.SEFCheckpoints
end
