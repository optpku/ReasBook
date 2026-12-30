/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_ObjectiveGraph
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_ZeroImage

/-! Coordinate and zero projections start with the system bits alone.
Keep the terminal-size budget together with the instruction subtotal. -/
namespace FlatnessBits.ObjectiveProjection
open Polynomial ObjectiveGraph ProjectionPolynomial

def project {n : ℕ} (j : Option (Fin (n + 1))) (xs : Bits) :=
  DirectionExtrema.consume n (IndexedCode.compute (routine j) xs)

theorem certified (n : ℕ) : ∃ p : Polynomial ℕ, ∀ {m : ℕ}
    (A : Matrix (Fin m) (Fin (n + 1)) ℚ) (b : Fin m → ℚ) (j : Option (Fin (n + 1))),
    ∃ t w, project j (system A b) = some (Projection.project A b (direction j),t) ∧
      Projection.Fits (Projection.project A b (direction j)) w ∧
      t + terminal (Projection.project A b (direction j)) w ≤
        p.eval (rational_linear_system_encoding_size A b) := by
  obtain ⟨p,hp⟩ := ObjectiveGraph.textbook (n+1)
  obtain ⟨q,hq⟩ := SerializedProjection.certified (n+1)
  refine ⟨p+q.comp (X+C ((n+1)*2)),?_⟩
  intro m A b j
  obtain ⟨a,ha,_,hb⟩ := hp A b j
  obtain ⟨k,w,hk,hw,hc⟩ := hq A b (direction j)
  obtain ⟨t,ht,he⟩ := DirectionExtrema.consume_spec A b (direction j) ha hk
  refine ⟨t,w,ht,hw,?_⟩
  rw [eval_add,eval_comp,eval_add,eval_X,eval_C]
  refine le_trans (Nat.add_le_add_right he _) ?_
  rw [Nat.add_assoc]
  exact Nat.add_le_add hb (hc.trans (evalMono q (Nat.add_le_add_left (ObjectiveGraph.size j) _)))

def zero (n : ℕ) (xs : Bits) : Option (Option (ℚ × ℚ) × ℕ) := do
  let (z,t) ← project (n:=n) none xs
  let (v,u) ← ReducedEndpoints.run z
  return (v,t+u)

private theorem feed {α β : Type} {x : Option α} {a : α} {f : α → Option β} {b : Option β}
    (h : x = some a) (e : f a = b) : (x >>= f) = b := by rw [h]; exact e

theorem zero_bound (n : ℕ) : ∃ p : Polynomial ℕ, ∀ {m : ℕ}
    (A : Matrix (Fin m) (Fin (n + 1)) ℚ) (b : Fin m → ℚ), ∃ t,
    zero n (system A b) = some (Projection.extrema A b 0,t) ∧
      t ≤ p.eval (rational_linear_system_encoding_size A b) := by
  obtain ⟨p,hp⟩ := certified n
  refine ⟨p+ReductionBudget.transform p,?_⟩
  intro m A b
  obtain ⟨t,w,ht,hw,hb⟩ := hp A b none
  have he : WordEndpoints.cost (Projection.project A b 0) ≤
      p.eval (rational_linear_system_encoding_size A b) :=
    (WordEndpoints.bound _ w hw).trans ((Nat.le_add_left _ _).trans hb)
  have hu := ReductionBudget.bounded (ReducedEndpoints.covers _) he
  refine ⟨t+ReducedEndpoints.cost (Projection.project A b 0),?_,?_⟩
  · unfold zero
    refine feed ht ?_
    refine feed (ReducedEndpoints.execution _) ?_
    rfl
  · rw [eval_add]
    exact Nat.add_le_add ((Nat.le_add_right _ _).trans hb) hu

theorem emptiness (n : ℕ) : ∃ p : Polynomial ℕ, ∀ {m : ℕ}
    (A : Matrix (Fin m) (Fin (n + 1)) ℚ) (b : Fin m → ℚ), ∃ v t,
    zero n (system A b) = some (v,t) ∧
      t ≤ p.eval (rational_linear_system_encoding_size A b) ∧
      (v = none ↔ rational_matrix_polyhedron A b = ∅) ∧
      (v = some (0,0) ↔ (rational_matrix_polyhedron A b).Nonempty) := by
  obtain ⟨p,hp⟩ := zero_bound n
  refine ⟨p,?_⟩
  intro m A b
  obtain ⟨t,ht,hb⟩ := hp A b
  exact ⟨_,t,ht,hb,ZeroImage.zero_none A b,ZeroImage.zero_pair A b⟩

end FlatnessBits.ObjectiveProjection
