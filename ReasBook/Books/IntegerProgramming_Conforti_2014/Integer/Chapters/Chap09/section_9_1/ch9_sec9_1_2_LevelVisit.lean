/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_LevelCursor

namespace FlatnessBits.LevelVisit

open LevelCursor LevelSelect Polynomial

noncomputable def charge (p : Polynomial ℕ) : Polynomial ℕ :=
  3*X+8+p+(2*(X*p)+3)

noncomputable def budget (p : Polynomial ℕ) := X * charge p + 5

theorem visited (body : Body) (out : ℤ → Bits) (p : Polynomial ℕ) (s : ℕ)
    (js : List ℤ) (hl : js.length ≤ s)
    (hj : ∀ j ∈ js, EncodingSize.integer j ≤ s)
    (hb : ∀ j ∈ js, ∃ t, body j = some (out j,t) ∧ t + (out j).length ≤ p.eval s)
    (k : ℕ) (hk : js.length < k) :
    ∃ t, visit body k (plain js) = some (js.flatMap out,t) ∧
      (js.flatMap out).length ≤ js.length * p.eval s ∧
      t + (js.flatMap out).length ≤ js.length * (charge p).eval s + 5 := by
  induction js generalizing k with
  | nil =>
    cases k with
    | zero => simp at hk
    | succ k => exact ⟨5,LevelCursor.stop _ _,by simp,by simp⟩
  | cons j js ih =>
    cases k with
    | zero => omega
    | succ k =>
      have h := hj j List.mem_cons_self
      rw [EncodingSize.integer_eq] at h
      obtain ⟨t,ht,bt⟩ := hb j List.mem_cons_self
      obtain ⟨u,hu,bu,cu⟩ := ih (Nat.le_of_succ_le hl)
        (fun i hi => hj i (List.mem_cons_of_mem _ hi)) (fun j hj => hb j (List.mem_cons_of_mem _ hj)) k
        (Nat.lt_of_succ_lt_succ hk)
      have hlen : (out j).length + (js.flatMap out).length ≤ (j::js).length * p.eval s := by
        rw [List.length_cons,Nat.succ_mul js.length]
        omega
      have hlen' := hlen.trans (Nat.mul_le_mul_right _ hl)
      rw [List.flatMap_cons,List.length_append]
      refine ⟨_,LevelCursor.next ht hu,hlen,?_⟩
      simp only [List.length_cons,Nat.succ_mul js.length]
      simp only [charge,eval_add,eval_mul,eval_X,eval_ofNat] at cu ⊢
      omega

theorem completed (body : Body) (out : ℤ → Bits) (p : Polynomial ℕ) (s : ℕ)
    (js : List ℤ) (hl : js.length ≤ s)
    (hj : ∀ j ∈ js, EncodingSize.integer j ≤ s)
    (hb : ∀ j ∈ js, ∃ t, body j = some (out j,t) ∧ t + (out j).length ≤ p.eval s) :
    ∃ t, LevelCursor.run body (plain js) = some (js.flatMap out,t) ∧
      t + (js.flatMap out).length ≤ (budget p).eval s := by
  obtain ⟨t,ht,_,bt⟩ := visited body out p s js hl hj hb _ (Nat.lt_succ_of_le (count js))
  refine ⟨t,ht,bt.trans ?_⟩
  rw [budget,eval_add,eval_mul,eval_X,eval_ofNat]
  exact Nat.add_le_add_right (Nat.mul_le_mul_right _ hl) _

end FlatnessBits.LevelVisit
