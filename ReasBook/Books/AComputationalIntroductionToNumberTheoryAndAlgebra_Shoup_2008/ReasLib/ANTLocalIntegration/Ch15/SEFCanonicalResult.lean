/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch15.SEFRejectionTime
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch4.Theorem_4_5_1
import Mathlib.Tactic
@[expose] public section
noncomputable section
namespace ANTLocal.Ch15.SEFMachine
open ANTLocal
open RandomIntRAM
open SEFCheckpoints
open ANTLocal.IntRAM (outputMatches serialize serializeInteger binaryDigits)
open scoped ENNReal
attribute [local instance] Classical.propDecidable

theorem singleton_unique {m:IntRAM.Memory} {a:ℤ} {out:List ℤ}
    (ha:outputMatches m [a]) (hb:outputMatches m out):out=[a]:=by
  have len:out.length=1:=by
    have h:=(ha 0 (by simp [serialize])).symm.trans (hb 0 (by simp [serialize]))
    simpa [serialize] using h.symm
  obtain ⟨b,rfl⟩:=List.length_eq_one_iff.mp len
  have form (x:ℤ):serialize [x]=(1:ℤ)::(if x<0 then 1 else 0)::((binaryDigits x.natAbs).length:ℤ)::(binaryDigits x.natAbs).map Int.ofNat:=by
    simp [serialize,serializeInteger]
  have sign: (if a<0 then (1:ℤ) else 0)=(if b<0 then 1 else 0):=by
    have h:=(ha 1 (by simp [form])).symm.trans (hb 1 (by simp [form]));simpa [form] using h
  have dl:(binaryDigits a.natAbs).length=(binaryDigits b.natAbs).length:=by
    have h:=(ha 2 (by simp [form])).symm.trans (hb 2 (by simp [form]));simpa [form] using h
  have ds:binaryDigits a.natAbs=binaryDigits b.natAbs:=by
    apply List.ext_getElem dl
    intro i hi hj
    have h:=(ha (i+3) (by simp [form];omega)).symm.trans (hb (i+3) (by simp [form];omega))
    simpa [form,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi,List.getElem?_eq_getElem hj] using h
  have read (x:ℕ):Nat.ofDigits 2 (binaryDigits x)=x:=by
    by_cases z:x=0
    · simp [binaryDigits,z,Nat.ofDigits]
    · simp [binaryDigits,z,Nat.ofDigits_digits]
  have eq:a.natAbs=b.natAbs:=by rw [←read a.natAbs,ds,read]
  congr 1
  cases a <;>cases b <;>simp_all

theorem final_weight {z:IntRAM.State} (tm:ℕ) {a:ℤ} (enc:outputMatches z.memory [a]) (spec:List ℤ→Prop):
    outputWeight spec ⟨z,.done,tm⟩=(if spec [a] then 1 else 0):=by
  have ok:(∃out,outputMatches z.memory out ∧ spec out)↔spec [a]:=by
    constructor
    · rintro ⟨out,h,g⟩;rwa [singleton_unique enc h] at g
    · intro g;exact ⟨_,enc,g⟩
  simp only [outputWeight,true_and,ok]

theorem terminal_segment (P:Program) (z:IntRAM.State) (tm k:ℕ):
    runSegment P ⟨z,.done,tm⟩ k=PMF.pure ⟨z,.done,tm⟩:=by
  induction k with
  | zero=>rfl
  | succ k ih=>rw [runSegment,ih,PMF.pure_bind];simp [step]

theorem terminal_cost {P:Program} {s:State} {z:IntRAM.State} {k:ℕ} (active:s.status=.running)
    (run:IntRAM.run (RandomIntRAM.deterministicCode P) s.core k=some z)
    (halt:P.getD z.pc (.deterministic .halt)=.deterministic .halt)
    {f:State→ℝ≥0∞} (pr:Progressing P f):
    potential P f s=f ⟨z,.done,s.time+k+1⟩:=by
  have seg:runSegment P s k=PMF.pure ⟨z,.running,s.time+k⟩:=by
    have h:=ANT.Ch4.TwoSquaresMachine.Timing.runSegment_of_projection P s.core z s.time k run
    cases s with | mk c st tm=>change st=.running at active;subst st;exact h
  have last:runSegment P s (k+1)=PMF.pure ⟨z,.done,s.time+k+1⟩:=by
    rw [runSegment,seg,PMF.pure_bind]
    simp [step,List.getD_eq_getElem?_getD] at halt ⊢
    rw [halt]
  rw [roll P pr s (k+1),last,mean_pure]
  simp only [potential,terminal_segment,mean_pure,ciSup_const]

end ANTLocal.Ch15.SEFMachine
