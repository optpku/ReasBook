/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_GraphJoin
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_GraphRows
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_GraphTail
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_IndexedCode
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_RowComparison

/-! Generate the complete graph of the addressed rational row. The
only input is the unary address followed by the original system. -/
namespace FlatnessBits.GraphBits
open GraphJoin RowAccess Polynomial
open BitRoutine (chain)
variable {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ) (i : Fin m)

def encoded := system (RowGraph.mat A i) (Graph.rhs b)

def routine (n : ℕ) : BitRoutine :=
  together (together (introCode n) ((DirectRow.routine n).seq (GraphRows.routine n)))
    (unindex.seq (GraphTail.routine n))

theorem emits : (routine n).Emits (indexed i.val (system A b)) (encoded A b i) := by
  have h := concat (concat (intro_spec A b i) (chain (DirectRow.emits A b i)
    (GraphRows.emits (A i)))) (chain (remove i.val _) (GraphTail.emits A b))
  have hr : rationals (Graph.rhs b) = rational 0 ++ rational 0 ++ rationals b := by
    simp only [Graph.rhs,rationals,List.ofFn_succ,Fin.cons_zero,Fin.cons_succ,
      List.flatMap_cons,List.append_assoc]
  unfold encoded system
  rw [hr,List.ofFn_succ,List.ofFn_succ (n:=m),List.flatMap_cons,List.flatMap_cons]
  simpa only [RowGraph.mat,Matrix.of_apply,Fin.cons_zero,Fin.cons_succ,
    system,List.append_assoc,routine] using h

theorem measured (n : ℕ) : ∃ p : Polynomial ℕ, ∀ {m : ℕ}
    (U : Matrix (Fin m) (Fin n) ℚ) (v : Fin m → ℚ) (j : Fin m), ∃ t,
    IndexedCode.compute (routine n) (indexed j.val (system U v)) = some (encoded U v j,t) ∧
      (encoded U v j).length < t ∧ t ≤ p.eval (system U v).length := by
  obtain ⟨p,hp⟩ := address (routine n)
  refine ⟨p,?_⟩
  intro m U v j
  obtain ⟨t,ht,hl,hb⟩ := IndexedCode.measured (emits U v j)
  exact ⟨t,ht,hl,hb.trans (hp U v j)⟩

end FlatnessBits.GraphBits
