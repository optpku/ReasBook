/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap07.section_7_5.ch7_sec7_5_theorem_7_26.Homogeneous

/-! Separation for the normalized polar uses a signed unit row test and
one actual query to the given optimization program. -/
namespace EllipsoidCut.Grid.Homogeneous
open EncodingSize FixedQuery
open scoped Matrix
variable {n m : ℕ}

def boxPlan (n : ℕ) := rows (signs n) (fun _ => 1) (List.finRange (n+n))

lemma box_ok (u : Vec n) : Separates (box n) u ((boxPlan n).run u).1.1 := by
  rw [Plan.run_correct]
  apply rows_correct
  · intro i y hy
    rw [Rat.cast_one]
    exact (box_eq y).mp hy i
  · intro h
    exact (box_eq _).mpr (fun i => by simpa using h i (by simp))

def pointTest (p : Plan n) (u : Vec (n+1)) :=
  let z := p.run (tail u)
  let w := rationalVector u+z.2+2
  match z.1.1 with
  | .vertex x =>
    let y := lift x
    let d := QueryBits.dot u y
    let b := polarPost (.vertex y,d.1)
    (b.1,w+rationalVector y+d.2+b.2)
  | _ => (.inside,w)

lemma point_written (p : Plan n) (u : Vec (n+1)) {a b}
    (e : (pointTest p u).1 = .cut a b) : rationalVector a ≤ (pointTest p u).2 := by
  simp only [pointTest,polarPost] at e ⊢
  cases h : (p.run (tail u)).1.1 <;> rw [h] at e <;> try contradiction
  dsimp only at e ⊢
  split at e
  · rename_i ht
    rw [if_pos ht]
    cases e
    dsimp only
    omega
  · contradiction

lemma point_ok {P : Set (V n)} (h : IsCompact P) (s : LinearOptimizationSolver P)
    (u : Vec (n+1)) (hu : realVec u ∈ box (n+1)) :
    Separates (polar P) u (pointTest s.program u).1 := by
  have hs := (s.execution (tail u)).1
  simp only [pointTest,polarPost,QueryBits.dot_eq,QueryBits.lt_iff]
  cases e : (s.program.run (tail u)).1.1 <;> rw [e] at hs
  case vertex x =>
    have eq : ((u ⬝ᵥ lift x : ℚ):ℝ) =
        realVec u 0 + realVec (tail u) ⬝ᵥ realVec x := by
      rw [cast_dot,dotProduct_comm,pair]; rfl
    dsimp only
    split
    · rename_i hh
      refine ⟨fun z hz => ?_,?_⟩
      · rw [pair,Rat.cast_one]; exact hz.2 _ hs.1
      · rw [dotProduct_comm,← cast_dot]
        exact_mod_cast hh
    · rename_i hh
      refine ⟨hu,fun y hy => ?_⟩
      apply (add_le_add_right (hs.2 y hy) (realVec u 0)).trans
      rw [← eq]
      exact_mod_cast le_of_not_gt hh
  case infeasible =>
    refine ⟨hu,fun x hx => ?_⟩
    rw [show P = ∅ from hs] at hx
    contradiction
  case unbounded =>
    obtain ⟨x,hx,_⟩ := hs 0
    have ha := (attainingOptimizer h ⟨x,hx⟩ s).correct (tail u)
    change Attains _ _ (s.program.eval (tail u)) at ha
    rw [Plan.run_correct] at e
    rw [show s.program.eval (tail u) = .unbounded from e] at ha
    contradiction
  all_goals contradiction

def setup (n : ℕ) := (n+n)*(n*(n+25)+n+8)+1

def execute (p : Plan n) (u : Vec (n+1)) :=
  let r := (boxPlan (n+1)).run u
  let w := setup (n+1)+r.2
  if Axis.inside r.1.1 then
    let z := pointTest p u
    (z.1,w+z.2)
  else (r.1.1,w)

def code (p : Plan n) : Callback.Code (n+1) where
  run := execute p
  written := by
    intro u a b e
    simp only [execute] at e ⊢
    split at e <;> rename_i he
    · rw [if_pos he]
      exact (point_written p u e).trans (Nat.le_add_left _ _)
    · rw [if_neg he]
      exact (cut_length _ _ e).trans (Nat.le_add_left _ _)

lemma code_ok {P : Set (V n)} (h : IsCompact P) (s : LinearOptimizationSolver P)
    (u : Vec (n+1)) : Separates (polar P) u (Callback.oracle (code s.program) u) := by
  have hb := box_ok u
  simp only [Callback.oracle,code,execute]
  cases e : ((boxPlan (n+1)).run u).1.1 <;> rw [e] at hb
  case inside => exact point_ok h s u hb
  case cut a b => exact ⟨fun z hz => hb.1 z hz.1,hb.2⟩
  all_goals contradiction

end EllipsoidCut.Grid.Homogeneous
