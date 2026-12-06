/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.BerlekampMachine.MultiplicityProbe
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.BerlekampMachine.BankRestart
import Mathlib.Tactic
@[expose] public section
namespace ANTLocal.Ch20.Berlekamp.MultiplicityProbe
open ANTLocal.Computation ANTLocal.Ch20.EDFMachine Polynomial ANTLocal.Ch20.Berlekamp.Handoff

def callable : Program := probe 0 30 32 ++ deterministic
  [.natConst 13 1,.jump 34,.natConst 13 0,.jump 34,.natConst 1 0,.halt]

private def smallWrite : Instr → Bool
  | .natConst d _ | .natAdd d _ _ | .natSub d _ _ | .natMul d _ _ | .natDiv d _ _ |
    .natMod d _ _ | .natLoad d _ => d<14
  | .natStore _ _ => false
  | _ => true

private theorem footprint : (RandomFieldRAM.deterministicCode callable).all smallWrite=true := by decide

private theorem step_frame {F : Type*} [Field F] (s : State F) (i : ℕ) (hi : 14 ≤ i) :
    (FieldRAM.step (RandomFieldRAM.deterministicCode callable) s).naturals i=s.naturals i := by
  classical
  rw [FieldRAM.step];split
  · rfl
  · cases rd : (RandomFieldRAM.deterministicCode callable)[s.pc]? with
    | none => rfl
    | some op =>
      have valid := List.all_eq_true.mp footprint op (List.mem_of_getElem? rd)
      cases op <;> dsimp only <;> simp only [smallWrite,decide_eq_true_eq] at valid <;>
        first | contradiction | rfl | exact Function.update_of_ne (by omega) _ _ | split <;> rfl

private theorem run_frame {F : Type*} [Field F] (I : FieldRAM.Input F) (t i : ℕ) (hi : 14 ≤ i) :
    (FieldRAM.run (RandomFieldRAM.deterministicCode callable) I t).naturals i=(FieldRAM.initial I).naturals i := by
  induction t with
  | zero => rfl
  | succ n ih => change (FieldRAM.step _ _).naturals i=_;rw [step_frame _ _ hi];exact ih

private theorem finish_flag {F : Type*} [Field F] (s : State F) (b : Bool)
    (pc : s.pc=if b then 30 else 32) (live : s.status=.running) :
    let t := (FieldRAM.step (RandomFieldRAM.deterministicCode callable))^[4] s
    t.status=.done ∧ t.naturals 13=(if b then 1 else 0) ∧ t.fields=s.fields ∧
      t.fieldOps=s.fieldOps ∧ t.fieldSpace=s.fieldSpace := by
  have f30 : (RandomFieldRAM.deterministicCode callable)[30]?=some (.natConst 13 1) := rfl
  have f31 : (RandomFieldRAM.deterministicCode callable)[31]?=some (.jump 34) := rfl
  have f32 : (RandomFieldRAM.deterministicCode callable)[32]?=some (.natConst 13 0) := rfl
  have f33 : (RandomFieldRAM.deterministicCode callable)[33]?=some (.jump 34) := rfl
  have f34 : (RandomFieldRAM.deterministicCode callable)[34]?=some (.natConst 1 0) := rfl
  have f35 : (RandomFieldRAM.deterministicCode callable)[35]?=some .halt := rfl
  cases b <;> simp only [Bool.false_eq_true,if_false,if_true] at pc ⊢ <;>
    simp [Function.iterate_succ_apply',FieldRAM.step,live,pc,f30,f31,f32,f33,f34,f35,FieldRAM.nextNat]

open scoped Classical in
/-- A fixed returning subroutine sets natural register 13 to the exact
divisibility flag and keeps all higher natural registers. -/
theorem call_run {F : Type*} [Field F] (I : FieldRAM.Input F) (d B U w T S : ℕ) (a p : F[X])
    (hd : (FieldRAM.initial I).naturals 8=d) (hB : (FieldRAM.initial I).naturals 9=B)
    (hU : (FieldRAM.initial I).naturals 10=U) (hw : (FieldRAM.initial I).naturals 11=w)
    (hT : (FieldRAM.initial I).naturals 5=T) (hS : (FieldRAM.initial I).naturals 12=S)
    (hm : p.Monic) (degree : p.natDegree=d) (aw : a.degree<(w:ℕ)) (dw : d≤w)
    (apart : B+d+1≤U) (fitsT : U+w≤T) (fitsS : U+w≤S) (sep : T≠S)
    (room : U+d ≤ I.fields.length)
    (data : ∀ k<w,(FieldRAM.initial I).fields (U+k)=a.coeff k)
    (base : ∀ k<d,(FieldRAM.initial I).fields (B+k)=p.coeff k) :
    ∃ n, let t := FieldRAM.run (RandomFieldRAM.deterministicCode callable) I n
      t.status=.done ∧ t.naturals 13=(if p∣a then 1 else 0) ∧
        t.fieldOps≤2*d*(w-d)+d ∧ t.fieldSpace≤max I.fields.length (max (T+1) (S+1)) ∧
        (∀ x, x≠T → x≠S → (x<U ∨ U+w≤x) → t.fields x=(FieldRAM.initial I).fields x) ∧
        ∀ i, 14 ≤ i → t.naturals i=(FieldRAM.initial I).naturals i := by
  classical
  have loc : Placed callable 0 (probe 0 30 32) := by
    intro i hi;simp only [callable,Nat.zero_add,List.getElem?_append_left hi]
  obtain ⟨k,go,live,charge,space,fields⟩ := probe_run callable I 0 0 30 32 d B U w T S a p
    loc rfl rfl hd hB hU hw hT hS hm degree aw dw apart fitsT fitsS sep room data base
  let ran := FieldRAM.run (RandomFieldRAM.deterministicCode callable) I
  let r := ran (0+k)
  obtain ⟨halt,flag,frame,op,sp⟩ := finish_flag r (decide (p∣a)) (by simpa only [decide_eq_true_eq] using go) live
  have iter : FieldRAM.run (RandomFieldRAM.deterministicCode callable) I ((0+k)+4) =
      (FieldRAM.step (RandomFieldRAM.deterministicCode callable))^[4] r := rfl
  refine ⟨0+k+4,?_,?_,?_,?_,?_,fun i hi => run_frame _ _ _ hi⟩
  all_goals rw [iter]
  · exact halt
  · simpa only [decide_eq_true_eq] using flag
  · change r.fieldOps ≤ 0 + (2*d*(w-d)+d) at charge
    exact op.trans_le (by simpa only [Nat.zero_add] using charge)
  · exact sp.trans_le space
  · intro i a b c
    exact (congrFun frame i).trans (fields i a b c)

end ANTLocal.Ch20.Berlekamp.MultiplicityProbe
end
