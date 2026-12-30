/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap04.section_4_8_2.ch4_sec4_8_2_theorem_4_36.Cost

/-! Full MILP feasibility as stated in §4.8.2. All dimensions vary.
The only restriction on a proposed certificate is its encoded length. -/
namespace MILP436
open ChapterOneCheck Polynomial

/-- Recover the charges for all visits independently of the Boolean answer.
In particular an early failed test cannot hide another row's arithmetic. -/
def visits {k : ℕ} (f : Fin k → Test) :=
  ((List.finRange k).map fun i => (f i).2 + k.size + 2).sum + 1

lemma every_visits {k : ℕ} (f : Fin k → Test) : (every f).2 = visits f := by
  have h (l : List (Fin k)) : (scan f l).2 =
      (l.map fun i => (f i).2 + k.size + 2).sum + 1 := by
    induction l with
    | nil => rfl
    | cons i l ih =>
      change (f i).2 + k.size + 2 + (scan f l).2 = _
      simp only [ih,List.map_cons,List.sum_cons,add_assoc]
  exact h _

theorem verify_breakdown (s : Input) (w : Table (compact s)) :
    (verify s w).2 =
      visits (fun j => discrete (w.x j)) + visits (fun j => sign (w.y j)) +
      visits (line (compact s) w) +
      ((compact s).m+2)*transfer (bits (compact s) + length w) + 2 + bits s + 1 := by
  simp only [verify,check,every_visits]

abbrev Certificate (p : Polynomial ℕ) (s : Input) :=
  {w : Table (compact s) // length w ≤ p.eval (bits s)}

/-- Completeness with a short witness, soundness even without the length
bound, and a single input-only polynomial for all length-bounded tests. -/
theorem certificates :
    ∃ p q : Polynomial ℕ, ∀ s : Input,
      (feasible s ↔ ∃ w : Certificate p s, (verify s w.val).1 = true) ∧
      (∀ w : Table (compact s), (verify s w).1 = true → feasible s) ∧
      (∀ w : Certificate p s, (verify s w.val).2 ≤ q.eval (bits s)) := by
  obtain ⟨p,hp⟩ := complete
  refine ⟨p,timePoly.comp (X+p),?_⟩
  intro s
  refine ⟨⟨?_,?_⟩,sound s,?_⟩
  · intro hs
    obtain ⟨w,hw,hv⟩ := hp s hs
    exact ⟨⟨w,hw⟩,hv⟩
  · rintro ⟨w,h⟩
    exact sound s w.val h
  · intro w
    rw [eval_comp,eval_add,eval_X]
    exact (verify_cost s w.val).trans (LP.poly_mono timePoly (Nat.add_le_add le_rfl w.property))

/-- Theorem 4.36. The nonnegative mixed-integer feasibility problem is in NP. -/
theorem theorem_4_36 : (problem bits feasible).inNP := by
  obtain ⟨p,_,hp⟩ := certificates
  exact np (C := Certificate p) (fun _ w => length w.val)
    (fun s w => verify s w.val) p timePoly (fun _ w => w.property)
    (fun s w => verify_cost s w.val) (fun s => (hp s).1)

end MILP436
