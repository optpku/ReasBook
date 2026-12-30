/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_5.ch9_sec9_5_exercise_9_10_SearchCost
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_5.ch9_sec9_5_exercise_9_10_WordDispatch

/-! Exercise 9.10. Accumulate the instructions charged by the word dispatch
at each positive dimension, including all failed branches visited before
success. The leaf and reconstruction routines retain their own receipts.
The bound excludes unmetered transformations and scheduling. -/

namespace FlatnessBits.WordVisit
open Binary BranchSearch Polynomial
open Metered (Call Calls ChildRun Within first layer layer_spec first_spec fan finish pipeline_calls)
variable {n m : ℕ}

def visit (f : Call) {m : ℕ} : {n : ℕ} → ChildRun m n
  | 0, _, b =>
    let r := leafRun b
    some (r.answer.map Witness.seed,r.bits)
  | _ + 1, A, b => do
    let (a,t) ← WordDispatch.run f A b
    match a with
    | .infeasible => return (none,t)
    | .point z => return (some (Witness.seed z),t)
    | .split d l u =>
      let c := makeCut d l u
      let (r,k) ← first (layer c A b (visit f)) c.levels
      return (r,t + k)

noncomputable def callPoly (p q : Polynomial ℕ) (w : ℕ → Polynomial ℕ) : ℕ → Polynomial ℕ
  | 0 => C 5 * X + C 6
  | n+1 => WordDispatch.budget p q w n + C (fan n) * (callPoly p q w n).comp (childPoly n p)

theorem visit_spec {f : Call} {s : FullStep} {p q : Polynomial ℕ}
    (hf : FullSpec s) (hs : OutputBound s p) (hq : Calls f s q)
    (w : ℕ → Polynomial ℕ) (hw : WordDispatch.RowBounds w)
    (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)
    (hc : IsCompact (rational_matrix_polyhedron A b)) :
    Within (visit f A b) (search (plan s) A b)
      ((callPoly p q w n).eval (rational_linear_system_encoding_size A b)) := by
  induction n generalizing b with
  | zero =>
    have hl := (leaf_spec b).2.2.2.1
    rw [visit,search,callPoly,eval_add,eval_mul,eval_C,eval_X,eval_C,empty_arity A]
    exact ⟨_,rfl,hl⟩
  | succ n ih =>
    obtain ⟨t,ht,hb⟩ := WordDispatch.dispatch_spec hs hq w hw A b hc
    rw [visit,search,callPoly,eval_add,eval_mul,eval_C,eval_comp]
    simp only [ht, Option.bind_eq_bind, Option.bind]
    cases he : plan s A b with
    | infeasible => exact ⟨t,rfl,hb.trans (Nat.le_add_right _ _)⟩
    | point z => exact ⟨t,rfl,hb.trans (Nat.le_add_right _ _)⟩
    | split d l u =>
      let c := makeCut d l u
      let size := rational_linear_system_encoding_size A b
      let bound := (callPoly p q w n).eval ((childPoly n p).eval size)
      have len : c.levels.length ≤ fan n := by
        have hn := plan_narrow hf A b hc
        rw [he,Narrow] at hn
        exact (Nat.cast_le (α := ℝ)).mp (hn.2.2.1.trans (Nat.le_ceil _))
      have step (j : ℤ) (hj : j ∈ c.levels) :
          Within (layer c A b (visit f) j) (atLayer c A b (search (plan s)) j) bound := by
        apply layer_spec
        intro hd
        have hret := retained_length hs hf A b hc he hj hd
        have hchild := child_length c A b j hret
        have hcompact := reduced_compact A b c.T (c.origin j) (NormalForm.transform_spec d).1 hc
        obtain ⟨v,hv,hk⟩ := ih (c.childA A) (c.childb A b j) hcompact
        exact ⟨v,hv,hk.trans (evalMono _ hchild)⟩
      obtain ⟨v,hv,hk⟩ := first_spec _ _ c.levels bound step
      refine ⟨t+v,?_,Nat.add_le_add hb (hk.trans (Nat.mul_le_mul_right _ len))⟩
      change (do
        let (r,k) ← first (layer c A b (visit f)) c.levels
        pure (r,t+k)) = _
      rw [hv]
      rfl

def runCompact (f : Call) (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ) :=
  (visit f A b).map fun z ↦ finish z.1 z.2

theorem compact_spec {f : Call} {s : FullStep} {p q : Polynomial ℕ}
    (hf : FullSpec s) (hs : OutputBound s p) (hq : Calls f s q)
    (w : ℕ → Polynomial ℕ) (hw : WordDispatch.RowBounds w)
    (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)
    (hc : IsCompact (rational_matrix_polyhedron A b)) :
    Within (runCompact f A b) (recursive (plan s) A b)
      ((callPoly p q w n + (pathPolynomial n).comp (dataPoly p n)).eval
        (rational_linear_system_encoding_size A b)) := by
  obtain ⟨t,ht,hb⟩ := visit_spec hf hs hq w hw A b hc
  rw [runCompact,ht,← project,eval_add,eval_comp]
  cases he : search (plan s) A b with
  | none => exact ⟨t,rfl,hb.trans (Nat.le_add_right _ _)⟩
  | some r =>
    have hr := trace_valid (plan s) A b he
    have hs' := data_length hs hf A b hc he
    have hcost := hr.total
    rw [← eval_pathPolynomial] at hcost
    exact ⟨_,rfl,Nat.add_le_add hb (hcost.trans (evalMono _ hs'))⟩

def measuredSearch (s : Pipeline) (ts : Terms)
    (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ) :=
  runCompact (fun A b ↦ readResult s ts A b) (BoxReduction.matrix A) (BoxReduction.boundedRhs A b)

/-- A fixed-dimension polynomial for the measured subprograms, for all
row counts, including unbounded and lower-dimensional inputs. -/
theorem measured_subcalls (s : Pipeline) (ts : Terms) (ht : ∀ x, fuel ts x = s.bound.eval x)
    (hp : ∀ n, PolytopeCorrect s n) (n : ℕ) :
    ∃ P : Polynomial ℕ, ∀ {m : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ),
      ∃ r t, measuredSearch s ts A b = some (r,t) ∧
        t ≤ P.eval (rational_linear_system_encoding_size A b) ∧
        (∀ z, r = some z → Int.cast ∘ z ∈ rational_matrix_polyhedron A b) ∧
        (r = none ↔ ¬ contains_integral_point (rational_matrix_polyhedron A b)) := by
  obtain ⟨p,hs⟩ := full_length s ts ht hp
  obtain ⟨q,hq⟩ := pipeline_calls s ts ht hp
  obtain ⟨w,hw⟩ := WordDispatch.row_bounds
  refine ⟨(callPoly p q w n + (pathPolynomial n).comp (dataPoly p n)).comp (boxPoly n),?_⟩
  intro l A b
  obtain ⟨t,h,hb⟩ := compact_spec (full_spec s ts ht hp) hs hq w hw
    (BoxReduction.matrix A) (BoxReduction.boundedRhs A b)
    (BoxReduction.compact A b (BoxReduction.radius A b))
  refine ⟨runSearch s ts A b,t,h,?_,search_spec_of_pipeline s ts ht hp A b⟩
  rw [eval_comp]
  exact hb.trans (evalMono _ (box_length A b))

/-- Reuse the exact 9.7(2) interface. The finite fuel description is
obtained once and is independent of the dimension and of the input. -/
theorem subcalls_of_uniform (h : UniformPolytopeFlatness) :
    ∃ (s : Pipeline) (ts : Terms), (∀ n, PolytopeCorrect s n) ∧
      (∀ x, fuel ts x = s.bound.eval x) ∧
      ∀ n, ∃ P : Polynomial ℕ, ∀ {m : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ),
        ∃ r t, measuredSearch s ts A b = some (r,t) ∧
          t ≤ P.eval (rational_linear_system_encoding_size A b) ∧
          (∀ z, r = some z → Int.cast ∘ z ∈ rational_matrix_polyhedron A b) ∧
          (r = none ↔ ¬ contains_integral_point (rational_matrix_polyhedron A b)) := by
  obtain ⟨s,hp⟩ := h
  obtain ⟨ts,ht⟩ := terms_exist s.bound
  exact ⟨s,ts,hp,ht,measured_subcalls s ts ht hp⟩

end FlatnessBits.WordVisit
