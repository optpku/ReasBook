/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.FastFactor.BatchPadding
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.FastFactor.BatchCopy
import Mathlib.Tactic

/-! Connect the modular-composition batch output directly to the exact
DDF loop. The coefficient reads on entry have the producer's `h²` stride. -/
@[expose] public section
namespace ANTLocal.Ch20.FastFactor
open Polynomial ANTLocal.Computation.FieldRAM EDFMachine

def batchReadCode (e : ℕ) : ANTLocal.Computation.FieldRAM.Program :=
  (batchPortSetup.map NatCommand.emit) ++ (batchPaddingCode (e+22) ++
  (batchCopyCode (e+36) true ++ batchCopyCode (e+57) false))

attribute [local irreducible] run

set_option maxRecDepth 1600 in
/-- Move both completed tables to the DDF reader's banks with no extra
field arithmetic. The leading monic coefficient and `H 0 = X` are written
by the executable padding segment, including when `deg f = 1`. -/
theorem batch_read_run {F : Type*} [Field F] [Fintype F] (P : ANTLocal.Computation.FieldRAM.Program)
    (x : Input F) (t e h src : ℕ) (w : TableLayout) (m : w.m=h+1) (fits : w.n ≤ h*h)
    (above : w.cap ≤ src+h*w.degree) (f : F[X]) (mono : f.Monic) (degree : w.degree=f.natDegree)
    (G H : ℕ → F[X]) (X0 : H 0=X) (site : ∀ j < 78, P[e+j]?=(batchReadCode e)[j]?)
    (pc : (run P x t).pc=e) (live : (run P x t).status=.running)
    (r17 : (run P x t).naturals 17=w.degree) (r721 : (run P x t).naturals 721=h)
    (r722 : (run P x t).naturals 722=src)
    (low : ∀ j < w.degree, (run P x t).fields j=f.coeff j)
    (gData : ∀ i < h, ∀ j < h*h, (run P x t).fields (src+h*w.degree+w.m*(h*h)+i*(h*h)+j)=(G (i+1)).coeff j)
    (bData : ∀ i < h, ∀ j < h*h, (run P x t).fields (src+h*w.degree+(i+1)*(h*h)+j)=(H (i+1)).coeff j) :
    ∃ ticks, let s := run P x t
             let z := run P x (t+ticks)
             z.pc=e+78 ∧ z.status=.running ∧ z.naturals 60=w.degree ∧ z.naturals 64=w.m ∧
             (∀ i < w.n, z.fields i=f.coeff i) ∧
             (∀ j, 0 < j → j < w.m → ∀ i < w.n, z.fields (w.A+(j-1)*w.n+i)=(G j).coeff i) ∧
             (∀ j, j < w.m → ∀ i < w.n, z.fields (w.B+j*w.n+i)=(H j).coeff i) ∧
             z.fieldOps=s.fieldOps ∧ z.fieldSpace ≤ max s.fieldSpace (src+h*w.degree+(w.m+h)*(h*h)) := by
  obtain ⟨setup,rest⟩ := @table_placed_parts _ P _ _ e (show ∀ j < (batchReadCode e).length,_ from site)
  obtain ⟨pad,rest⟩ := table_placed_parts rest
  obtain ⟨gs,bs⟩ := table_placed_parts rest
  let p := src+h*w.degree
  let span := p+(w.m+h)*(h*h)
  obtain ⟨ports,pc0,l0,r90,r91,f0,o0,s0⟩ := batch_ports_run P x t e src h w m setup pc live r17 r721 r722
  obtain ⟨dt,pp,pl,pt,pf,px,pk,po,ps⟩ := batch_padding_run P x (t+22) (e+22) h p w f mono degree ports pc0 l0 r90 r91
    (fun i hi => (congrFun f0 i).trans (low i hi)) pad
  let T0 := t+22+dt
  obtain ⟨g,p1,l1,r1,gOut,gKeep,go,gsp⟩ := batch_copy_run P x T0 (e+36) h p w true m fits above gs pt pp pl
  let Tg := T0+g
  obtain ⟨b,p2,l2,r2,bOut,bKeep,bo,bsp⟩ := batch_copy_run P x Tg (e+57) h p w false m fits above bs r1 p1 l1
  let Tb := Tg+b
  simp only [batchCopyDest,batchCopySource,if_true,Bool.false_eq_true,if_false] at gOut gKeep bOut bKeep
  have sn : w.n=w.degree+1 := rfl
  have U : w.U=2*w.n+2 := rfl
  have ranges := w.table_start
  have front := w.before_output
  have B : w.B=w.A+h*w.n := by simp [TableLayout.B,m]
  have cap : w.cap=w.B+w.n+h*w.n := by rw [TableLayout.cap,m,Nat.succ_mul];omega
  have up : w.cap ≤ p := above
  have high j (hj : p ≤ j) : (run P x T0).fields j=(run P x t).fields j :=
    (pk j (by omega)).trans (congrFun f0 j)
  have time : t+(Tb-t)=Tb := by dsimp [Tb,Tg,T0];omega
  refine ⟨Tb-t,?_⟩;dsimp only;rw [time]
  refine ⟨p2,l2,r2.deg,r2.block,?_,?_,?_,?_,?_⟩
  · intro i hi
    exact (bKeep i (Or.inl (by omega))).trans ((gKeep i (Or.inl (by omega))).trans (pf i hi))
  · intro j jp jm i hi
    have jint : j-1 < h := by omega
    have row := Nat.mul_le_mul_right w.n (show (j-1)+1 ≤ h by omega)
    rw [Nat.succ_mul] at row
    have out := gOut (j-1) jint i hi
    have old := gData (j-1) jint i (hi.trans_le fits)
    rw [Nat.sub_add_cancel jp] at old
    exact (bKeep _ (Or.inl (by omega))).trans (out.trans ((high _ (by omega)).trans old))
  · intro j jm i hi
    cases j with
    | zero =>
      rw [X0,Nat.zero_mul,Nat.add_zero]
      exact (bKeep _ (Or.inl (by omega))).trans ((gKeep _ (Or.inr (by omega))).trans (px i hi))
    | succ j =>
      have jj : j < h := by omega
      have out := bOut j jj i hi
      have old := bData j jj i (hi.trans_le fits)
      have plus : w.B+(j+1)*w.n+i=w.B+w.n+j*w.n+i := by rw [Nat.succ_mul];omega
      have addr : p+h*h+j*(h*h)+i=p+(j+1)*(h*h)+i := by rw [Nat.succ_mul];omega
      rw [plus]
      apply out.trans
      rw [addr]
      exact (gKeep _ (Or.inr (by omega))).trans ((high _ (by omega)).trans old)
  · exact bo.trans (go.trans (po.trans o0))
  · change (run P x Tb).fieldSpace ≤ max (run P x t).fieldSpace span
    change (run P x Tb).fieldSpace ≤ max (run P x Tg).fieldSpace span at bsp
    change (run P x Tg).fieldSpace ≤ max (run P x T0).fieldSpace span at gsp
    change (run P x T0).fieldSpace ≤ max (run P x (t+22)).fieldSpace (w.B+w.n) at ps
    rw [s0] at ps
    have top : p ≤ span := by dsimp [span];omega
    omega

end ANTLocal.Ch20.FastFactor
