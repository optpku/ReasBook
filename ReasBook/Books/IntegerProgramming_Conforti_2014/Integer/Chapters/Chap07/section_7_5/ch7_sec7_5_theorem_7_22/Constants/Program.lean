/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap07.section_7_5.ch7_sec7_5_theorem_7_22.Constants.Bounds

/-! The existing executable receives fixed, proved values of all four
parameters. No radius, cutoff, or geometric witness is a runtime input. -/
namespace Explicit722.Constants
open EllipsoidCut EllipsoidCut.Grid
open Exact722 (Input)
variable {m n : ℕ}

def config : Config := ⟨0,2,0,2⟩

/-- Specialize the two branches of Grid.bounded_feasibility with our
numerical vertex estimate. -/
theorem bounded (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)
    (hb : Bornology.IsBounded (rational_matrix_polyhedron A b)) :
    (interpret (decideSystem 0 2 A b).1).IsCorrect A b ∧
    (decideSystem 0 2 A b).2 ≤ systemCost n (length A b) 0 2 := by
  refine ⟨?_,system_le _ _ _ _⟩
  by_cases hn : 1 < n
  · let L := length A b
    let H := major 0 2 (n+L)
    let B := n+H
    let r := insideBits n L H
    obtain ⟨ha,hd,_⟩ := entries A b
    obtain ⟨k,v,e,hw,hk⟩ := bounded_vertices hb
    have hs := Grid.search_spec hn (outer e hw) r (table_correct A b)
    simp only [decideSystem,if_pos hn,(run_spec hn _ _ _ _).1]
    change (interpret (Grid.search B r (oracle (.direct (table A b))))).IsCorrect A b
    cases eq : Grid.search B r (oracle (.direct (table A b))) with
    | some x => rw [eq] at hs; exact hs
    | none =>
      rw [eq] at hs
      change interior (rational_matrix_polyhedron A b) = ∅
      by_contra h
      obtain ⟨z,hz⟩ := Grid.inner ha hd e hw hk (Set.nonempty_iff_ne_empty.mpr h)
      exact hs z hz
  · simp only [decideSystem,if_neg hn]
    exact small_correct A b (by omega) hb

def algorithm (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ) := solve config A b

theorem correct (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ) :
    (interpret (algorithm A b).1).IsCorrect A b :=
  let i : Input := ⟨m,n,A,b⟩
  original config i (radius A b) (bounded _ _ (bounded_call config i)).1

theorem theorem722 :
    ∃ p : Polynomial ℕ, ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ),
      (interpret (algorithm A b).1).IsCorrect A b ∧
      (algorithm A b).2 ≤ p.eval (n + length A b) := by
  obtain ⟨q,hq⟩ := system_polynomial 0 2
  have hw : Rate size (fun i => (call config i).2) :=
    Bound.down ((size_rates.2.1.add (enlarged config)).eval q)
      fun i => (system_le 0 2 _ _).trans (hq _ _)
  obtain ⟨p,hp⟩ := cost config hw
  exact ⟨p,fun {m n} A b => ⟨correct A b,hp ⟨m,n,A,b⟩⟩⟩

def program (u : Rows m n) := execute config u

theorem serialized :
    ∃ p : Polynomial ℕ, ∀ {m n : ℕ} (u : Rows m n),
      let r := program u
      (interpret (decode n r.message)).IsCorrect u.A u.b ∧
      traffic config u ≤ r.charges.total ∧ r.charges.total ≤ p.eval (n + length u.A u.b) := by
  obtain ⟨p,h⟩ := theorem722
  refine ⟨p,?_⟩
  intro m n u
  have g := h u.A u.b
  rw [algorithm,solve,Rows.repack] at g
  dsimp only [program]
  rw [execute_decode]
  exact ⟨g.1,accounting config u,g.2⟩

end Explicit722.Constants
