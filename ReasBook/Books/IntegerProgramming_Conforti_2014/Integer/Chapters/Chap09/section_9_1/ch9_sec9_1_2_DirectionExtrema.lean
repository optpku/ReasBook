/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_DirectionBits
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_SerializedExtrema

/-! For a positive dimension, feed the encoded integer direction and
the constraint bits to the graph machine and consume its output directly.
Later eliminations and endpoint evaluation still use host orchestration. -/
namespace FlatnessBits.DirectionExtrema
open Polynomial ProjectionPolynomial

def consume (n : ℕ) (graph : Option (Bits × ℕ)) : Option (Projection.System 1 × ℕ) := do
  let (ys,a) ← graph
  let (z,t) ← RoutedTable.step (n+1) ys
  let (v,u) ← SerializedProjection.first z
  return (v,a+t+u)

def project (n : ℕ) (xs : Bits) :=
  consume n (IndexedCode.compute (DirectionBits.routine (n+1)) xs)

def run (n : ℕ) (xs : Bits) : Option (Option (ℚ × ℚ) × ℕ) := do
  let (z,t) ← project n xs
  let (a,u) ← ReducedEndpoints.run z
  return (a,t+u)

private theorem feed {α β : Type} {x : Option α} {a : α} {f : α → Option β} {b : Option β}
    (h : x = some a) (e : f a = b) : (x >>= f) = b := by rw [h]; exact e

variable {m n : ℕ} (A : Matrix (Fin m) (Fin (n + 1)) ℚ)
    (b : Fin m → ℚ) (d : Fin (n + 1) → ℤ)

theorem consume_spec {graph : Option (Bits × ℕ)} {a k : ℕ}
    (ha : graph = some (DirectionBits.encoded A b d, a))
    (hk : SerializedProjection.project A b d = some (Projection.project A b d, k)) :
    ∃ t, consume n graph = some (Projection.project A b d,t) ∧ t ≤ a+k := by
  let s := WordProjection.graph A b d
  obtain ⟨r,hr,_⟩ := EmitSystem.linear ⟨s.m,n+2,s.A,s.b⟩
  change EmitSystem.run ⟨s.m,n+2,s.A,s.b⟩ = some (system s.A s.b,r) at hr
  obtain ⟨t,ht,_⟩ := RoutedTable.step_spec s.A s.b
  obtain ⟨u,hu,_⟩ := SerializedProjection.first_spec (Projection.step s.A s.b)
  have he : SerializedProjection.first s =
      some (Projection.first (Projection.step s.A s.b),r+t+u) := by
    rw [SerializedProjection.first]
    refine feed hr ?_
    refine feed ht ?_
    refine feed hu ?_
    rfl
  have hd := Prod.mk.inj (Option.some.inj (he.symm.trans hk))
  refine ⟨a+t+u,?_,by have := hd.2; omega⟩
  rw [consume,← hd.1]
  refine feed ha ?_
  refine feed ht ?_
  refine feed hu ?_
  rfl

theorem first_step {a k : ℕ}
    (ha : IndexedCode.compute (DirectionBits.routine (n + 1)) (DirectionBits.input A b d) =
      some (DirectionBits.encoded A b d, a))
    (hk : SerializedProjection.project A b d = some (Projection.project A b d, k)) :
    ∃ t, project n (DirectionBits.input A b d) = some (Projection.project A b d,t) ∧
      t ≤ a+k := by
  exact consume_spec A b d ha hk

theorem certified (n : ℕ) : ∃ p : Polynomial ℕ, ∀ {m : ℕ}
    (U : Matrix (Fin m) (Fin (n + 1)) ℚ) (v : Fin m → ℚ) (c : Fin (n + 1) → ℤ),
    ∃ t, run n (DirectionBits.input U v c) = some (Projection.extrema U v c,t) ∧
      t ≤ p.eval (size U v c) := by
  obtain ⟨p,hp⟩ := DirectionBits.textbook (n+1)
  obtain ⟨q,hq⟩ := SerializedProjection.certified (n+1)
  refine ⟨p+q+ReductionBudget.transform q,?_⟩
  intro m U v c
  obtain ⟨a,ha,_,hc⟩ := hp U v c
  obtain ⟨k,w,hk,hw,hb⟩ := hq U v c
  obtain ⟨t,ht,ht'⟩ := first_step U v c ha hk
  have he : WordEndpoints.cost (Projection.project U v c) ≤ q.eval (size U v c) :=
    (WordEndpoints.bound _ w hw).trans ((Nat.le_add_left _ _).trans hb)
  have hu := ReductionBudget.bounded (ReducedEndpoints.covers _) he
  refine ⟨t+ReducedEndpoints.cost (Projection.project U v c),?_,?_⟩
  · rw [run]
    refine feed ht ?_
    refine feed (ReducedEndpoints.execution _) ?_
    rfl
  · rw [eval_add,eval_add]
    exact Nat.add_le_add (ht'.trans (Nat.add_le_add hc ((Nat.le_add_right _ _).trans hb))) hu

theorem spec (hc : IsCompact (rational_matrix_polyhedron A b))
    {ans : Option (ℚ × ℚ)} {t : ℕ}
    (h : run n (DirectionBits.input A b d) = some (ans, t)) :
    FlagExtrema.answer A b d ans := by
  obtain ⟨_,hp⟩ := certified n
  obtain ⟨_,hu,_⟩ := hp A b d
  rw [(Prod.mk.inj (Option.some.inj (h.symm.trans hu))).1]
  exact Projection.extrema_spec A b d hc

end FlatnessBits.DirectionExtrema
