/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap07.section_7_5.ch7_sec7_5_theorem_7_26.SupportPointed

/-! Page 320 asks for the direction when the objective is unbounded.
No access to the optimizer's instructions or to a prescribed ray list is
needed. An improving direction suffices, without an anchor in the answer. -/
namespace EllipsoidCut.Grid.Support
open EncodingSize FixedQuery Homogeneous Opaque
open Truncate (directions)
open scoped Matrix
variable {n m k : ℕ}

inductive Reply (n : ℕ)
  | empty
  | point (x : Vec n)
  | improve (d : Vec n)

def Valid (P : Set (V n)) (q : Vec n) : Reply n → Prop
  | .empty => P = ∅
  | .point x => Optimizes P q (.vertex x)
  | .improve d => P.Nonempty ∧ realVec d ∈ directions P ∧ 0 < realVec q ⬝ᵥ realVec d

def forget : Axis.Result n → Reply n
  | .empty => .empty
  | .finite x _ => .point x
  | .ray _ d => .improve d

lemma of_axis {P : Set (V n)} {q : Vec n} {r : Axis.Result n} (h : Axis.Correct P q r) :
    Valid P q (forget r) := by
  cases r with
  | empty => exact h
  | finite => exact h.1
  | «ray» => exact ⟨⟨_,h.1⟩,h.2.2,h.2.1⟩

def Reply.size : Reply n → ℕ
  | .empty => 1
  | .point x | .improve x => 1+rationalVector x

/-- The caller copies each answer and charges for the tag and vector.
The supplied cost is solely the work of the optimizer itself. -/
structure Solver (n : ℕ) where
  ask : Vec n → Reply n × ℕ

def Solver.cost (p : Solver n) (q : Vec n) :=
  let z := p.ask q
  z.2+z.1.size

def run (p : Solver n) (u : Vec (n+1)) : Action (n+1) × ℕ :=
  let z := p.ask (tail u)
  let w := rationalVector u+(z.2+z.1.size)+2
  match z.1 with
  | .empty => (.inside,w)
  | .improve d =>
    let a := Replay.rayRow d
    (.cut a 0,w+rationalVector a+2)
  | .point x =>
    let a := lift x
    let g := QueryBits.dot u a
    let b := polarPost (.vertex a,g.1)
    (b.1,w+rationalVector a+g.2+b.2)

def supportCode (p : Solver n) : Callback.Code (n+1) where
  run := run p
  written := by
    intro u a b e
    simp only [run,polarPost] at e ⊢
    cases h : (p.ask (tail u)).1 <;> rw [h] at e
    case empty => contradiction
    case improve =>
      cases e
      dsimp only
      omega
    case point =>
      dsimp only at e ⊢
      split at e <;> rename_i ht
      · rw [if_pos ht]
        cases e
        dsimp only
        omega
      · contradiction

lemma support_ok {P : Set (V n)} (p : Solver n) (hs : ∀ q, Valid P q (p.ask q).1)
    (u : Vec (n+1)) :
    Separates (Replay.support P) u (Callback.oracle (supportCode p) u) := by
  have h := hs (tail u)
  simp only [Callback.oracle,supportCode,run,polarPost,QueryBits.dot_eq,QueryBits.lt_iff]
  cases e : (p.ask (tail u)).1 <;> rw [e] at h
  case empty =>
    intro y hy
    rw [show P = ∅ from h] at hy
    contradiction
  case improve d =>
    refine ⟨fun z hz => ?_,?_⟩
    · rw [Replay.ray_pair,Rat.cast_zero]
      exact support_direction h.1 hz h.2.1
    · rw [Replay.ray_pair,Rat.cast_zero]
      exact h.2.2
  case point x =>
    have eq : ((u ⬝ᵥ lift x : ℚ):ℝ) = realVec u 0+realVec (tail u) ⬝ᵥ realVec x := by
      rw [cast_dot,dotProduct_comm,pair]; rfl
    dsimp only
    split <;> rename_i ht
    · refine ⟨fun z hz => ?_,?_⟩
      · rw [pair,Rat.cast_one]; exact hz _ h.1
      · rw [dotProduct_comm,← cast_dot]
        exact_mod_cast ht
    · intro y hy
      apply (add_le_add_right (h.2 y hy) (realVec u 0)).trans
      rw [← eq]
      exact_mod_cast le_of_not_gt ht

def callback (p : Solver n) := wrap 0 (supportCode p)

lemma callback_ok {P : Set (V n)} (p : Solver n) (hs : ∀ q, Valid P q (p.ask q).1)
    (u : Vec (n+1)) : Separates (polar P) u (Callback.oracle (callback p) u) := by
  rw [Replay.polar_region]
  exact wrap_ok _ _ (support_ok p hs) u

end EllipsoidCut.Grid.Support
