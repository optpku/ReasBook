/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_RowFields
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_SingletonEnds

/-! A comparison of the two extrema of a projected row uses canonical
rational encodings, including the signs and reduced denominators. -/
namespace FlatnessBits.RowComparison
open Polynomial
variable {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)

def graph (v : Fin n → ℚ) : Projection.System (n + 1) :=
  ⟨m+2,Matrix.of <| Fin.cons (Fin.cons 1 (fun j ↦ -v j))
    (Fin.cons (Fin.cons (-1) v) (fun k ↦ Fin.cons 0 (A k))),Graph.rhs b⟩

theorem graph_spec (i : Fin m) : graph A b (A i) = RowGraph.graph A b i := rfl

def check (s : Projection.System 1) : Option (Bool × ℕ) := do
  let (z,t) ← ReducedEndpoints.run s
  let (eq,u) ← SingletonEnds.check z
  return (eq,t+u)

theorem terminal (s : Projection.System 1) (k : ℕ) (h : Projection.Fits s k) :
    ∃ t, check s = some (SingletonEnds.same (Endpoints.bounds s.A s.b),t) ∧
      t ≤ ReducedEndpoints.cost s + (1000*k+1000) := by
  obtain ⟨u,hu,hb⟩ := SingletonEnds.certified s k h
  refine ⟨ReducedEndpoints.cost s+u,?_,Nat.add_le_add_left hb _⟩
  simp only [check,ReducedEndpoints.execution,Option.bind_eq_bind,Option.bind_some,hu]
  rfl

theorem combine (v : Fin n → ℚ) (z : Option (ℚ × ℚ)) :
    (decide (v ≠ 0) && SingletonEnds.same z) = WordFixed.flag v z := by
  rcases z with _ | ⟨l,u⟩ <;> simp [WordFixed.flag,SingletonEnds.same]

theorem rows_le : m ≤ rational_linear_system_encoding_size A b :=
  (vector_size_ge b).trans (Nat.le_add_left _ _)

theorem row_width (i : Fin m) :
    Projection.Fits (Projection.first (RowGraph.graph A b i))
      (2*(4^n*(rational_linear_system_encoding_size A b+3+1))+1) :=
  Projection.first_fits _ _ (RowGraph.fits A b i)

end FlatnessBits.RowComparison
