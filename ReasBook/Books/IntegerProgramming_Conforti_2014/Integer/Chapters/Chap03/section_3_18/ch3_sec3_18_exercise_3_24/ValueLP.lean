/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap03.section_3_18.ch3_sec3_18_exercise_3_24.DenseLP

/-! Project the full page 320 output to the value-only LP interface.
The charge for the full run remains, including the anchor and direction
in the unbounded case and the exact rational optimum otherwise. -/
namespace LPCalls.Dense
open ChapterOneCheck EncodingSize EllipsoidCut EllipsoidCut.Grid Polynomial
open EllipsoidCut.Grid.Objective FixedQuery
open scoped Matrix
variable {n : ℕ}

def project : Axis.Result n → Reply
  | .empty => .empty
  | .finite _ v => .optimum v
  | .ray _ _ => .unbounded

lemma answers (q : Query) {r : Axis.Result q.n} (h : Axis.Correct (region q.sys) q.c r) :
    Answers q (project r) := by
  cases r with
  | empty =>
    have he : region q.sys = ∅ := h
    intro x
    rw [he]
    exact Set.notMem_empty x
  | finite x v =>
    have hv : value q (realVec x) = (v:ℝ) := by rw [h.2,cast_dot]; rfl
    exact ⟨⟨_,h.1.1,hv⟩,fun z hz => (h.1.2 z hz).trans_eq hv⟩
  | «ray» x d =>
    intro t
    let u := realVec q.c ⬝ᵥ realVec x
    let w := realVec q.c ⬝ᵥ realVec d
    let k := max 0 ((t-u+1)/w)
    have hw : 0 < w := h.2.1
    have hb : t-u+1 ≤ k*w := (div_le_iff₀ hw).mp (le_max_right ..)
    refine ⟨_,h.2.2 _ h.1 k (le_max_left ..),?_⟩
    change t < realVec q.c ⬝ᵥ (realVec x+k • realVec d)
    rw [dotProduct_add,dotProduct_smul,smul_eq_mul]
    change t < u+k*w
    linarith

lemma combine_size (x d : Vec n) (v w : ℚ) :
    (project (Truncate.combine x d v w).1).bits ≤ (Truncate.combine x d v w).2 := by
  simp only [Truncate.combine]
  split <;> simp only [project,Reply.bits] <;> omega

lemma reply_size (a b : Phase) (q : Query) :
    (project (full a b q).1).bits ≤ (full a b q).2 := by
  simp only [full,Objective.optimize]
  split
  · simp only [project,Reply.bits]; omega
  · split
    · simp only [project,Reply.bits]; omega
    · exact (combine_size ..).trans (Nat.le_add_left ..)

/-- Allow a padded input scan for each dense row plus the header,
building the row tests and their cut branches once, and a separate
copy of the projected answer. The optimizer itself pays for its calls. -/
def solver (a b : Phase) : Solver := fun q =>
  let z := full a b q
  let r := project z.1
  (r,Equal324.move q.bits + z.2 + r.bits)

noncomputable def bill (p : Polynomial ℕ) : Polynomial ℕ :=
  (X+1)*(8*X+12) + 3*p.comp (2*X)

theorem certified : ∃ a b : Phase, ∃ p : Polynomial ℕ,
    Correct (solver a b) ∧ Timed (solver a b) p := by
  obtain ⟨a,b,p,h⟩ := uniform
  refine ⟨a,b,bill p,fun q => answers q (h q).1,fun q => ?_⟩
  have ht := (h q).2
  have hs := reply_size a b q
  simp only [solver,Equal324.move,bill,eval_add,eval_mul,eval_comp,eval_X,eval_one,eval_ofNat]
  omega

/-- The original chapter-one interface, with both fields taken from
the same value solver and no separately supplied timing function. -/
def routine (a b : Phase) (p : Polynomial ℕ) (h : Timed (solver a b) p) :
    Equal324.Routine where
  toFun q := (solver a b q).1
  runtime q := (solver a b q).2
  timeBound := p
  runtime_le q := (Nat.le_add_right ..).trans (h q)
  outputSizeBound := p
  outputSize_le q := (Nat.le_add_left ..).trans (h q)

lemma invoke_eq (a b : Phase) (p : Polynomial ℕ) (h : Timed (solver a b) p) :
    Equal324.invoke (routine a b p h) = solver a b := rfl

end LPCalls.Dense
