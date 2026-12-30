/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_LevelMarks

namespace FlatnessBits.LevelScreen

open Polynomial LevelSelect LevelMarks

theorem generated : ∃ p : Polynomial ℕ, ∀ (g s : ℕ) (js : List ℤ),
    g.size ≤ s → js.length ≤ s → (∀ j ∈ js, EncodingSize.integer j ≤ s) →
    ∃ t, emit g js = some (tagged (mark g) js,t) ∧ t ≤ js.length * p.eval s + 2 := by
  obtain ⟨p,hp⟩ := produced
  refine ⟨p + (2*volume+3),?_⟩
  intro g s js hg hl hj
  induction js with
  | nil => exact ⟨2,by simp [emit,RoutineRun.attached,tagged],by simp⟩
  | cons j js ih =>
    obtain ⟨t,ht,bt⟩ := hp g j s hg (hj _ List.mem_cons_self)
    obtain ⟨u,hu,bu⟩ := ih (Nat.le_of_succ_le hl)
      (fun k hk => hj k (List.mem_cons_of_mem j hk))
    let x := mark g j :: integer j
    let y := tagged (mark g) js
    have he : tagged (mark g) (j :: js) = x ++ y := rfl
    have h := space (mark g) (j :: js) s hl hj
    rw [he,List.length_append] at h
    refine ⟨t+u+(2*(x.length+y.length)+3),?_,?_⟩
    · rw [he]
      simp only [emit,ht,hu,Option.bind_eq_bind,Option.bind_some,Option.pure_def,QueueFields.cat_spec]
      rfl
    · simp only [List.length_cons,Nat.succ_mul js.length] at h ⊢
      simp only [eval_add,eval_mul,eval_ofNat] at bu ⊢
      omega

def run (g : ℕ) (js : List ℤ) := do
  let (xs,u) ← emit g js
  let (ys,t) ← select xs
  return (ys,u+t)

theorem screened : ∃ p : Polynomial ℕ, ∀ (g s : ℕ) (js : List ℤ),
    g.size ≤ s → js.length ≤ s → (∀ j ∈ js, EncodingSize.integer j ≤ s) →
    ∃ t, run g js = some (plain (js.filter (mark g)),t) ∧
      t + (plain (js.filter (mark g))).length ≤ p.eval s := by
  obtain ⟨p,hp⟩ := generated
  refine ⟨X*p+3*volume+4,?_⟩
  intro g s js hg hl hj
  obtain ⟨u,hu,bu⟩ := hp g s js hg hl hj
  refine ⟨u+cost (mark g) js,?_,?_⟩
  · simp only [run,hu,execution,Option.bind_eq_bind,Option.bind_some,Option.pure_def]
  · have h := space (mark g) js s hl hj
    have hb := bound (mark g) js
    have ht := Nat.mul_le_mul_right (p.eval s) hl
    simp only [cost,eval_add,eval_mul,eval_ofNat,eval_X]
    omega

end FlatnessBits.LevelScreen
