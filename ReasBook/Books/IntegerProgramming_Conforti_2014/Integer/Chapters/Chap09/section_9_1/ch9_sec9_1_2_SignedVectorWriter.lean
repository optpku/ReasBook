/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_QueueBuild

/-! Write the actual signed coordinates before the point/direction tag.
This includes the integer output programs and stack copies. Conversion
from typed integers to fixed-width input words is still external. -/
namespace FlatnessBits.SignedVectorWriter
open Polynomial QueueBuild QueueFields
variable {n : ℕ}

def put (z : ℤ) : Output :=
  let w := EncodingSize.integer z
  (run SignedOutput.code (Binary.word w z) (SignedOutput.fuel w)).get (by
    obtain ⟨_,ht⟩ := SignedOutput.execution w z le_rfl
    rw [ht]
    rfl)

theorem signed (z : ℤ) : Writes (put z) (integer z) SignedOutput.bound := by
  let w := EncodingSize.integer z
  obtain ⟨t,ht⟩ := SignedOutput.execution w z le_rfl
  refine ⟨t,Option.get_of_eq_some _ ht,?_⟩
  have hb := (cost_bounds ht).2.1
  rw [← SignedOutput.bound_eval] at hb
  refine hb.trans (evalMono _ ?_)
  simp only [w,integer,List.length_cons,natural_length,EncodingSize.integer_eq]
  omega

def tagged (b : Bool) (z : Fin n → ℤ) : Output :=
  if n = 0 then RoutineRun.attach [b] []
  else
    let (xs,t) := QueueBuild.collect put (List.ofFn z)
    let (ys,u) := RoutineRun.attach [b] xs
    (ys,t+u)

noncomputable def budget := limit SignedOutput.bound + (2*X+3)

theorem spec (b : Bool) (z : Fin n → ℤ) :
    ∃ t, tagged b z = (b :: vector z,t) ∧
      (b :: vector z).length < t ∧ t ≤ budget.eval (b :: vector z).length := by
  rw [tagged]
  split
  · rename_i he
    subst n
    refine ⟨3,by simp [RoutineRun.attached,vector],by simp [vector],?_⟩
    rw [budget,eval_add,eval_add,eval_mul,eval_X,eval_ofNat,eval_ofNat]
    omega
  · obtain ⟨t,ht,hb⟩ := writes put integer signed (fun _ ↦ List.cons_ne_nil _ _) (List.ofFn z)
    change t ≤ (limit SignedOutput.bound).eval (vector z).length at hb
    refine ⟨t+(1+2*(vector z).length+2),?_,by rw [List.length_cons]; omega,?_⟩
    · simp only [ht,RoutineRun.attached,vector]
      rfl
    · rw [budget,eval_add,eval_add,eval_mul,eval_X,eval_ofNat,eval_ofNat,List.length_cons]
      exact Nat.add_le_add (hb.trans (evalMono _ (Nat.le_succ _))) (by omega)

def result (a : Sum (Fin n → ℤ) (Fin n → ℤ)) : Output :=
  a.elim (tagged false) (tagged true)

theorem certified (a : Sum (Fin n → ℤ) (Fin n → ℤ)) :
    ∃ t, result a = (encodeAnswer a,t) ∧ (encodeAnswer a).length < t ∧
      t ≤ budget.eval (encodeAnswer a).length := by
  cases a with
  | inl z => exact spec false z
  | inr d => exact spec true d

end FlatnessBits.SignedVectorWriter
