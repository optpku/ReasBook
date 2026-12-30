/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_5.ch9_sec9_5_exercise_9_10_BitPath
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_5.ch9_sec9_5_exercise_9_10_Pipeline

/-! Exercise 9.10. Run the existing branch strategy with machine-based
affine reconstruction on every successful return. A rejected branch cannot
have completed a lift: a lift following a child success always succeeds.
Only the back-substitution programs are charged to Witness.ticks. -/

namespace FlatnessBits.Binary
open BranchSearch
variable {n m : ℕ}

inductive Agrees : Option (Witness n) → Option (Fin n → ℤ) → Prop
  | miss : Agrees none none
  | hit {r : Witness n} : Built r → Agrees (some r) (some r.point)

theorem first_agrees (xs : List ℤ) (f : ℤ → Option (Witness n)) (g : ℤ → Option (Fin n → ℤ))
    (h : ∀ j, Agrees (f j) (g j)) : Agrees (xs.findSome? f) (xs.findSome? g) := by
  induction xs with
  | nil => exact .miss
  | cons a xs ih =>
    cases hf : f a <;> cases hg : g a <;>
      have ha := h a <;> rw [hf,hg] at ha
    · simpa [List.findSome?,hf,hg] using ih
    · cases ha
    · cases ha
    · simpa [List.findSome?,hf,hg] using ha

abbrev Scan (m n : ℕ) :=
  Matrix (Fin m) (Fin n) ℚ → (Fin m → ℚ) → Option (Witness n)

def atLayer (c : Cut n) (A : Matrix (Fin m) (Fin (n + 1)) ℚ) (b : Fin m → ℚ)
    (child : Scan m n) (j : ℤ) : Option (Witness (n + 1)) :=
  if coefficientGcd c.d ∣ j then
    (child (c.childA A) (c.childb A b j)).bind (liftBits c.D (c.origin j))
  else none

theorem layer_agrees (c : Cut n) (A : Matrix (Fin m) (Fin (n + 1)) ℚ) (b : Fin m → ℚ)
    (child : Scan m n) (orig : Child m n)
    (ih : ∀ A b, Agrees (child A b) (orig A b)) (j : ℤ) :
    Agrees (atLayer c A b child j) (c.atLevel A b orig j) := by
  unfold atLayer Cut.atLevel
  by_cases hd : coefficientGcd c.d ∣ j
  · rw [if_pos hd,if_pos hd]
    generalize ha : child (c.childA A) (c.childb A b j) = u
    generalize hb : orig (c.childA A) (c.childb A b j) = v
    have hp := ih (c.childA A) (c.childb A b j)
    rw [ha,hb] at hp
    cases hp with
    | miss => exact .miss
    | @hit r hr =>
      rw [Option.bind_some, liftBits_spec]
      exact .hit (.step hr (recover_spec _ _ _))
  · rw [if_neg hd,if_neg hd]
    exact .miss

def search (s : Strategy) {m : ℕ} : {n : ℕ} → Scan m n
  | 0, _, b => (leafRun b).answer.map Witness.seed
  | _ + 1, A, b =>
    match s A b with
    | .infeasible => none
    | .point z => some (Witness.seed z)
    | .split d lo hi =>
      let c := makeCut d lo hi
      c.levels.findSome? (atLayer c A b (search s))

/-- Agreement holds even before any geometric premise about s is used. -/
theorem agrees (s : Strategy) (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ) :
    Agrees (search s A b) (recursive s A b) := by
  induction n generalizing b with
  | zero =>
    rw [search,recursive]
    cases (leafRun b).answer with
    | none => exact .miss
    | some y => exact .hit (.seed y)
  | succ n ih =>
    rw [search,recursive]
    cases s A b with
    | infeasible => exact .miss
    | point z => exact .hit (.seed z)
    | split d lo hi =>
      exact first_agrees _ _ _ (layer_agrees (makeCut d lo hi) A b _ _ ih)

theorem project (s : Strategy) (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ) :
    (search s A b).map Witness.point = recursive s A b := by
  generalize hu : search s A b = u
  generalize hv : recursive s A b = v
  have h := agrees s A b
  rw [hu,hv] at h
  cases h <;> rfl

theorem trace_valid (s : Strategy) (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)
    {r : Witness n} (h : search s A b = some r) : Built r := by
  have hr := agrees s A b
  rw [h] at hr
  generalize recursive s A b = v at hr
  cases hr with
  | hit hp => exact hp

theorem search_answers {s : Strategy} (hs : Admissible s)
    (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ) (hc : IsCompact (rational_matrix_polyhedron A b)) :
    Answers A b ((search s A b).map Witness.point) := by
  rw [project]
  exact recursive_answers hs A b hc

def runAll (s : Strategy) (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ) :=
  search s (BoxReduction.matrix A) (BoxReduction.boundedRhs A b)

/-- The polynomial here concerns the retained path data only. -/
theorem all_spec {s : Strategy} (hs : Admissible s)
    (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ) :
    (∀ r, runAll s A b = some r →
      Int.cast ∘ r.point ∈ rational_matrix_polyhedron A b ∧ Built r ∧
      r.trace.length ≤ n ∧ r.ticks ≤ (pathPolynomial n).eval r.dataSize) ∧
    (runAll s A b = none ↔ ¬ contains_integral_point (rational_matrix_polyhedron A b)) := by
  obtain ⟨hp,hn⟩ := BoxReduction.solve_spec A b hs
  have he : (runAll s A b).map Witness.point = BoxReduction.solve A b s := project _ _ _
  rw [← he] at hp hn
  refine ⟨fun r h ↦ ?_, by simpa only [Option.map_eq_none_iff] using hn⟩
  have hr := trace_valid s (BoxReduction.matrix A) (BoxReduction.boundedRhs A b) h
  rw [eval_pathPolynomial]
  exact ⟨hp _ (by rw [h]; rfl),hr,hr.depth,hr.total⟩

theorem from_pipeline (s : Pipeline) (ts : Terms) (ht : ∀ x, fuel ts x = s.bound.eval x)
    (hp : ∀ n, PolytopeCorrect s n) (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ) :
    let result := runAll (plan (full s ts)) A b
    (∀ r, result = some r → Int.cast ∘ r.point ∈ rational_matrix_polyhedron A b ∧
      Built r ∧ r.trace.length ≤ n ∧ r.ticks ≤ (pathPolynomial n).eval r.dataSize) ∧
    (result = none ↔ ¬ contains_integral_point (rational_matrix_polyhedron A b)) :=
  all_spec (plan_admissible (full_spec s ts ht hp)) A b

end FlatnessBits.Binary
