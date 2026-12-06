/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch15.SEFCompleteCollection
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch15.SourceSEFCosets
import Mathlib.Tactic
@[expose] public section
noncomputable section
namespace ANTLocal.Ch15.SEFCollection
open SEFCheckpoints AntStatements.Ch15
open scoped BigOperators ENNReal

def iidMean {X:Type*} (p:PMF X):(k:ℕ) → (List X → ℝ≥0∞) → ℝ≥0∞
  | 0,g=>g []
  | k+1,g=>mean p (fun x=>iidMean p k (fun xs=>g (x::xs)))

theorem iid_map {X Y:Type*} (p:PMF X) (f:X → Y) (k:ℕ) (g:List Y → ℝ≥0∞):
    iidMean (p.map f) k g=iidMean p k (fun xs=>g (xs.map f)):=by
  induction k generalizing g with
  | zero=>rfl
  | succ k ih=>simp only [iidMean,mean_map];congr 1;funext x;exact ih (fun xs=>g (f x::xs))

theorem iid_congr {X:Type*} (p:PMF X) (k:ℕ) (g h:List X → ℝ≥0∞)
    (eq: ∀ xs,xs.length=k → g xs=h xs):iidMean p k g=iidMean p k h:=by
  induction k generalizing g h with
  | zero=>exact eq [] rfl
  | succ k ih=>
    simp only [iidMean];congr 1;funext x;apply ih;intro xs len;exact eq (x::xs) (by simp [len])

theorem remaining_iid {w n y d:ℕ} [Fintype (fixedGood w n y d)] [Nonempty (fixedGood w n y d)]
    (tail:List ℕ → ℝ≥0∞) (k:ℕ) (H:List ℕ):remainingMean w n y d tail k H =
      iidMean (PMF.uniformOfFintype (fixedGood w n y d)) k (fun xs=>tail (H++xs.map (fun x=>x.val.val))):=by
  induction k generalizing H with
  | zero=>simp [remainingMean,iidMean]
  | succ k ih=>simp only [remainingMean,iidMean];congr 1;funext x;simpa only [List.append_assoc,List.cons_append,List.nil_append,List.map_cons] using ih (H++[x.val.val])

def consTuple (X:Type*) (k:ℕ):X×(Fin k → X)≃(Fin (k+1) → X) where
  toFun x:=Fin.cons x.1 x.2
  invFun f:=(f 0,fun j=>f j.succ)
  left_inv x:=by simp
  right_inv f:=by funext j;exact Fin.cases (by simp) (fun i=>by simp) j

theorem tuple_head {X:Type*} (p:PMF X) (k:ℕ) (g:(Fin (k+1) → X) → ℝ≥0∞):
    mean (sourceSEFProductLaw (k+1) (fun _=>p)) g =
      mean p (fun a=>mean (sourceSEFProductLaw k (fun _=>p)) (fun tail=>g (Fin.cons a tail))):=by
  unfold mean
  change (∑' r:(Fin (k+1) → X),(∏ i,p (r i))*g r)=∑' a:X,p a*∑' r:(Fin k → X),(∏ i,p (r i))*g (Fin.cons a r)
  rw [←(consTuple X k).tsum_eq,ENNReal.tsum_prod']
  simp only [consTuple,Equiv.coe_fn_mk,Fin.prod_univ_succ,Fin.cons_zero,Fin.cons_succ,mul_assoc,ENNReal.tsum_mul_left]

theorem tuple_iid {X:Type*} (p:PMF X) (k:ℕ) (g:List X → ℝ≥0∞):
    mean (sourceSEFProductLaw k (fun _=>p)) (fun r=>g (List.ofFn r))=iidMean p k g:=by
  induction k generalizing g with
  | zero=>
    letI : Unique (Fin 0 → X):=⟨⟨Fin.elim0⟩,fun f=>funext fun i=>Fin.elim0 i⟩
    simp [mean,sourceSEFProductLaw,iidMean]
    change 1*g []=g [];exact one_mul _
  | succ k ih=>
    rw [tuple_head,iidMean];congr 1;funext x
    simpa only [List.ofFn_succ,Fin.cons_zero,Fin.cons_succ] using ih (fun xs=>g (x::xs))
end ANTLocal.Ch15.SEFCollection
