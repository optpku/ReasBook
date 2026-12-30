/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap01.section_1_7.ch1_sec1_7_exercise_1_12.Certificates

/-! Exercise 1.12 (iii). A feasible candidate is optimal exactly when
its objective is a valid upper bound. The candidate itself discharges
the nonemptiness condition for the multiplier theorem. -/
namespace ChapterOneCheck.LP.Optimum
open Matrix EncodingSize Polynomial

structure Input where
  s : Pack
  c : Fin s.n → ℚ
  x : Fin s.n → ℚ

def length (i : Input) := bits i.s + rationalVector i.c + rationalVector i.x

def Optimal (i : Input) : Prop :=
  rm i.s.sys.A *ᵥ rv i.x ≤ rv i.s.sys.b ∧
  ∀ y, rm i.s.sys.A *ᵥ y ≤ rv i.s.sys.b → rv i.c ⬝ᵥ y ≤ rv i.c ⬝ᵥ rv i.x

def table (i : Input) : Pack :=
  if (i.s.sys.check i.x).1 then mult i.s i.c (QueryBits.dot i.c i.x).1 else constant false

def build (i : Input) : Job :=
  let z := i.s.sys.check i.x
  let d := QueryBits.dot i.c i.x
  let r := emit (3*length i+3) (if z.1 then mult i.s i.c d.1 else constant false)
  (r.1,z.2+d.2+1+r.2)

lemma spec (i : Input) : Optimal i ↔ Feas (build i).1 := by
  have h := (System.check_spec i.s.sys i.x).trans (qc _ _)
  simp only [Optimal,build,emit,materialize_eq]
  split
  next hz =>
    have hf := h.mp hz
    rw [and_iff_right hf, mult_spec,
      ← valid_inequality_iff_exists_nonneg_row_multiplier _ _ _ _ ⟨rv i.x,hf⟩]
    simp [is_valid_inequality, polyhedron_le_set, QueryBits.dot_eq,rv,dotProduct]
  next hz => simp [constant_spec,← h,hz]

noncomputable def budget : Polynomial ℕ :=
  let t := 3*X+3
  let u := (4*t+2)^3
  (X*(2*(100*(5*X+3+3)^4)+1+X+2)+1) + 100*(X+3)^4 + 1 +
    (u+(u+1)*((u+1)*(12*(t+3))))

lemma cost (i : Input) : charge (build i) ≤ budget.eval (length i) := by
  have hx : rationalVector i.x ≤ length i := Nat.le_add_left _ _
  have hb : i.s.sys.bitsOf ≤ length i := by unfold length bits; omega
  have hn := dimension i.x
  have hs : extent i.s ≤ length i := by unfold extent length bits; omega
  have hl : rationalVector i.c + rationalVector i.x ≤ length i := by unfold length; omega
  have ht : extent (table i) ≤ (4*(3*length i+3)+2)^3 := by
    unfold table
    split
    · refine mult_size _ _ _ (by omega) (fun j => ?_) ?_ (by omega)
      · have := entry i.c j
        omega
      · have := QueryBits.dot_size_le i.c i.x
        omega
    · exact (constant_size false).trans (by nlinarith [Nat.zero_le (length i ^ 2), Nat.zero_le (length i ^ 3)])
  have h₁ := System.check_cost i.s.sys i.x hb hx
  have h₂ := (QueryBits.dot_cost_le i.c i.x).trans (QueryBits.bound_mono hl)
  have h₃ := emit_le (table i) (le_refl (3*length i+3)) ht
  rw [show charge (build i) = (i.s.sys.check i.x).2+(QueryBits.dot i.c i.x).2+1+
      charge (emit (3*length i+3) (table i)) by simp only [charge,build,table]; ring]
  simpa only [budget,eval_add,eval_mul,eval_pow,eval_one,eval_ofNat,eval_X,System.limit,
    QueryBits.bound] using Nat.add_le_add (Nat.add_le_add (Nat.add_le_add h₁ h₂) (le_refl 1)) h₃

theorem exercise_1_12_iii :
    (problem length Optimal).inNP ∧ (problem length Optimal).inCoNP :=
  classify build budget cost spec

end ChapterOneCheck.LP.Optimum
