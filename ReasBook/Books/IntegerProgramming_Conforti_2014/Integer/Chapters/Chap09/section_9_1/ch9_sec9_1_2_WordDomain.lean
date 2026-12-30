/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_5.ch9_sec9_5_exercise_9_10_WordRows
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_WordBounded

/-! Executable compact full-dimensional input test. The rejection branches
keep the arithmetic cost already incurred, and skip all later tests. -/
namespace FlatnessBits.WordDomain
open Polynomial
variable {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)

def noFixed : Option (Bool × ℕ) := do
  if n = 0 then return (true,0)
  let (i,t) ← WordRows.scan A b
  return (i.isNone,t)

def rowCost := if n = 0 then 0 else WordRows.cost A b

theorem rows_spec (hc : IsCompact (rational_matrix_polyhedron A b))
    (hne : (rational_matrix_polyhedron A b).Nonempty) :
    noFixed A b = some (DomainTest.noFixed A b,rowCost A b) := by
  cases n with
  | zero => rfl
  | succ n => simp [noFixed,rowCost,WordRows.scan_spec A b hc hne,DomainTest.noFixed]

def check : Option (Bool × ℕ) := do
  let (bounded,t) ← WordBounded.check A b
  if !bounded then return (false,t)
  let (zero,u) ← WordExtrema.run A b 0
  if zero.isNone then return (false,t+u)
  let (ok,v) ← noFixed A b
  return (ok,t+u+v)

def cost :=
  let t := WordBounded.cost A b
  if BoundedTest.check A b then
    let u := WordExtrema.cost A b 0
    if (Projection.extrema A b 0).isNone then t+u else t+u+rowCost A b
  else t

theorem execution : check A b = some (DomainTest.check A b,cost A b) := by
  cases hb : BoundedTest.check A b with
  | false => simp [check,WordBounded.execution,hb,DomainTest.check,cost]
  | true =>
    have hc := BoundedTest.sound A b hb
    cases he : Projection.extrema A b 0 with
    | none => simp [check,WordBounded.execution,hb,WordExtrema.execution,he,DomainTest.check,cost]
    | some p =>
      have hne : (rational_matrix_polyhedron A b).Nonempty := by
        by_contra hem
        have he' := (Projection.extrema_none A b 0 hc).mpr (Set.not_nonempty_iff_eq_empty.mp hem)
        rw [he] at he'
        contradiction
      simp [check,WordBounded.execution,hb,WordExtrema.execution,he,rows_spec A b hc hne,
        DomainTest.check,cost]

theorem specification : (∃ t, check A b = some (true,t)) ↔
    (interior (rational_matrix_polyhedron A b)).Nonempty ∧
      IsCompact (rational_matrix_polyhedron A b) := by
  rw [execution,← DomainTest.check_iff]
  simp

theorem all_cost : cost A b ≤
    WordBounded.cost A b + WordExtrema.cost A b 0 + WordRows.cost A b := by
  unfold cost rowCost
  dsimp only
  split_ifs <;> omega

theorem polynomial (d : ℕ) : ∃ p : Polynomial ℕ, ∀ {r : ℕ}
    (U : Matrix (Fin r) (Fin d) ℚ) (v : Fin r → ℚ),
    cost U v ≤ p.eval (system U v).length := by
  obtain ⟨p,hp⟩ := WordRows.polynomial d
  refine ⟨WordBounded.envelope d +
    (ProjectionPolynomial.poly d).comp (X + C (EncodingSize.integerVector (0 : Fin d → ℤ))) + p,?_⟩
  intro r U v
  refine (all_cost U v).trans (le_trans ?_ (evalMono _ (size_bounds U v).1))
  simp only [eval_add,eval_comp,eval_C,eval_X]
  exact Nat.add_le_add (Nat.add_le_add (WordBounded.bound U v) (WordExtrema.bound U v 0)) (hp U v)

end FlatnessBits.WordDomain
