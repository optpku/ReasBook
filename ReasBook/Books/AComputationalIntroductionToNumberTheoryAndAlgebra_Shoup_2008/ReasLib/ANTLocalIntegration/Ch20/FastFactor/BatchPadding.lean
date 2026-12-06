/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.FastFactor.BatchLayout
import Mathlib.Tactic

/-! The producer stores the low coefficients of the monic modulus. Restore
its leading one and materialize the DDF table's unstored zero-index row `X`. -/
@[expose] public section
namespace ANTLocal.Ch20.FastFactor
open Polynomial ANTLocal.Computation.FieldRAM

def batchPaddingCode (e : ℕ) : Program := tableMoveCode e 90 91 92 false ++
  [.natConst 62 0,.fieldConst 60 1,.fieldConst 99 1]

attribute [local irreducible] run

theorem batch_padding_run {F : Type*} [Field F] [Fintype F] (P : Program) (x : Input F) (t e h p : ℕ)
    (w : TableLayout) (f : F[X]) (hm : f.Monic) (degree : w.degree=f.natDegree)
    (ports : BatchPorts (run P x t) w h p) (pc : (run P x t).pc=e) (live : (run P x t).status=.running)
    (dest : (run P x t).naturals 90=w.B) (source : (run P x t).naturals 91=0)
    (low : ∀ j < w.degree, (run P x t).fields j=f.coeff j)
    (site : ∀ j < 14, P[e+j]?=(batchPaddingCode e)[j]?) :
    ∃ ticks, let s := run P x t
             let z := run P x (t+ticks)
             z.pc=e+14 ∧ z.status=.running ∧ BatchPorts z w h p ∧
             (∀ i < w.n, z.fields i=f.coeff i) ∧ (∀ i < w.n, z.fields (w.B+i)=(X : F[X]).coeff i) ∧
             (∀ j, w.B+w.n ≤ j → z.fields j=s.fields j) ∧
             z.fieldOps=s.fieldOps ∧ z.fieldSpace ≤ max s.fieldSpace (w.B+w.n) := by
  obtain ⟨move,tail⟩ := @table_placed_parts _ P _ _ e (show ∀ j < (batchPaddingCode e).length,_ from site)
  have c0 : P[e+11]?=some (.natConst 62 0) := tail 0 (by simp)
  have c1 : P[e+12]?=some (.fieldConst 60 1) := tail 1 (by simp)
  have c2 : P[e+13]?=some (.fieldConst 99 1) := tail 2 (by simp)
  have clear := table_move_run P x t e 90 91 92 w.B 0 w.n false (by decide) (by decide) (by decide) (by simp)
    move pc live dest source ports.width
  let T := t+5+(6*w.n+1)
  let u := run P x T
  let v := nextNat u 62 0
  let y := nextField v w.degree 1 [] 0
  let z := nextField y (w.B+1) 1 [] 0
  have up : u.pc=e+11 := clear.pc
  have ul : u.status=.running := clear.live
  have d : u.naturals 60=w.degree := (clear.regs 60 (by decide) (by decide) (by decide) (by decide) (by decide)).trans ports.deg
  have b : u.naturals 99=w.B+1 := (clear.regs 99 (by decide) (by decide) (by decide) (by decide) (by decide)).trans ports.pivot
  have V : run P x (T+1)=v := by rw [run];change step P u=_;simp [v,step,up,ul,c0]
  have Y : run P x (T+2)=y := by rw [run,V];simp [v,y,step,nextNat,up,ul,c1,d]
  have Z : run P x (T+3)=z := by rw [run,Y];simp [z,y,v,step,nextField,touch,nextNat,up,ul,c2,b]
  have n : w.n=w.degree+1 := rfl
  have pos := w.positive
  have pre := w.before_output
  have uB := w.table_start
  have uval : w.U=2*w.n+2 := rfl
  have lowRange : w.n ≤ w.B := by omega
  have regs : BatchPorts z w h p := ports.transfer (by simp [z,y,v,nextNat,nextField,touch]) (fun j choices => by
    change v.naturals j=_;rw [show v.naturals j=u.naturals j by simp [v,nextNat,Function.update_of_ne (show j ≠ 62 by omega)]]
    apply clear.regs <;> omega)
  have ticks : t+(T+3-t)=T+3 := by dsimp [T];omega
  refine ⟨T+3-t,?_⟩;dsimp only;rw [ticks,Z]
  refine ⟨by simp [z,y,v,nextNat,nextField,touch,up],ul,regs,?_,?_,?_,clear.ops,?_⟩
  · intro i hi
    change Function.update (Function.update u.fields w.degree 1) (w.B+1) 1 i=_
    rw [Function.update_of_ne (show i ≠ w.B+1 by omega)]
    by_cases de : i=w.degree
    · subst i;rw [Function.update_self,degree,hm.coeff_natDegree]
    · rw [Function.update_of_ne de,clear.frame _ (Or.inl (by omega))]
      exact low i (by omega)
  · intro i hi
    change Function.update (Function.update u.fields w.degree 1) (w.B+1) 1 (w.B+i)=_
    by_cases one : i=1
    · simp [one,coeff_X]
    · rw [Function.update_of_ne (show w.B+i ≠ w.B+1 by omega),Function.update_of_ne (show w.B+i ≠ w.degree by omega)]
      simpa [coeff_X,Ne.symm one] using clear.out i hi
  · intro j hj
    change Function.update (Function.update u.fields w.degree 1) (w.B+1) 1 j=_
    rw [Function.update_of_ne (show j ≠ w.B+1 by omega),Function.update_of_ne (show j ≠ w.degree by omega)]
    exact clear.frame _ (Or.inr hj)
  · change max (max u.fieldSpace (w.degree+1)) ((w.B+1)+1) ≤ _
    have space : u.fieldSpace ≤ max (run P x t).fieldSpace (w.B+w.n) := by simpa using clear.space
    omega

end ANTLocal.Ch20.FastFactor
