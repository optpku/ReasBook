/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_DirectRow
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_GraphHeader

/-! Wiring for the graph of a selected row. All duplication, temporary
framing, and output concatenation below are part of the instruction trace. -/
namespace FlatnessBits.GraphJoin
open Binary Polynomial Stream
open BitRoutine (duplicate dup chain first second)
open RowAccess (indexed)

def together (a b : BitRoutine) :=
  duplicate.seq (b.tail.seq (BitRoutine.head false a))

theorem concat {a b : BitRoutine} {x y z : Bits} (h : a.Emits x y) (g : b.Emits x z) :
    (together a b).Emits x (y ++ z) :=
  chain (dup x) (chain (second x g) (first false z h))

def erase : BitRoutine := ⟨[.halt],fun _ ↦ 1,⟨1,fun _ ↦ by simp⟩⟩

def unindex := BitRoutine.head false erase

theorem remove (k : ℕ) (tail : Bits) : unindex.Emits (indexed k tail) tail := by
  have h : erase.Emits (List.replicate k true) [] := ⟨1,rfl⟩
  exact first false tail h

def take : BitRoutine :=
  ⟨program (copyNat ⊙ₛ copyNat),fun x ↦ 1+x+x,⟨1+X+X,fun x ↦ by simp⟩⟩

theorem take_spec (m n : ℕ) (tail : Bits) :
    take.Emits (natural m ++ natural n ++ tail) (natural m ++ natural n) := by
  refine ⟨_,run_mono (((copy_nat m).seq (copy_nat n)).exact_run tail) ?_⟩
  simp only [take,List.length_append]
  omega

def introCode (n : ℕ) := unindex.seq (take.seq (GraphHeader.routine n))

theorem intro_spec {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ) (i : Fin m) :
    (introCode n).Emits (indexed i.val (system A b)) (natural (m+2) ++ natural (n+1)) := by
  have h := GraphHeader.emits n m []
  rw [List.append_nil,List.append_nil] at h
  refine chain (remove _ _) (chain ?_ h)
  rw [system,List.append_assoc (natural m ++ natural n)]
  exact take_spec _ _ _

def nonzero (n : ℕ) := (DirectRow.routine n).seq RowNonzero.routine

theorem nz_spec {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ) (i : Fin m) :
    (nonzero n).Emits (indexed i.val (system A b)) [decide (A i ≠ 0)] :=
  chain (DirectRow.emits A b i) (RowNonzero.emits _)

theorem address (r : BitRoutine) : ∃ p : Polynomial ℕ, ∀ {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ) (i : Fin m),
    r.fuel (indexed i.val (system A b)).length ≤ p.eval (system A b).length := by
  obtain ⟨p,hp⟩ := r.polynomial
  refine ⟨p.comp (3*X+1),?_⟩
  intro m n A b i
  rw [eval_comp,eval_add,eval_mul,eval_ofNat,eval_X,eval_one,← hp]
  exact evalMono _ (RowAccess.indexed_length A b i)

end FlatnessBits.GraphJoin
