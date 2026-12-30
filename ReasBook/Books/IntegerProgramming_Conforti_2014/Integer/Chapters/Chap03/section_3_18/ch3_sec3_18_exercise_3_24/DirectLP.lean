/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap03.section_3_18.ch3_sec3_18_exercise_3_24.FixedLP

/-! Use the existing low-dimensional branch of Theorem 7.26 on
dimensions zero and one. In all other dimensions use the two fixed
phases. Both branches are charged for the same dense input format. -/
namespace LPCalls.Dense.Fixed
open EncodingSize EllipsoidCut EllipsoidCut.Grid Polynomial

def plan (i : Data) : LinearSeparationSolver (constraints i) where
  program := table i.2.A i.2.b
  correct q := by
    have h := separates i q
    change FixedQuery.Separates _ _ ((table i.2.A i.2.b).run q).1.1 at h
    rw [FixedQuery.Plan.run_correct] at h
    exact h

lemma axis_paid {n : ℕ} (hn : n ≤ 1) (p : FixedQuery.Plan n) (c : Vec n) (L : ℕ) :
    (project (Axis.low 0 1 L p c).1).bits ≤ (Axis.low 0 1 L p c).2 := by
  rcases (show n = 0 ∨ n = 1 by omega) with rfl|rfl
  · simp only [Axis.low,Axis.zero]
    split <;> simp only [project,Reply.bits,show rational 0 = 2 by decide] <;> omega
  · simp only [Axis.low,Axis.one]
    generalize (Axis.locate p (Axis.direction c) (Axis.bits (major 0 1 L))) = r
    cases r.1 with
    | none => simp only [Axis.check,project,Reply.bits]; omega
    | some x =>
      simp only [Axis.check]
      split_ifs <;> simp only [project,Reply.bits] <;> omega

def low (q : Query) :=
  Axis.low 0 1 (width (data q)) (plan (data q)).program q.c

lemma low_spec (q : Query) (h : q.n ≤ 1) :
    Axis.Correct (region q.sys) q.c (low q).1 ∧
    (low q).2 ≤ Axis.lowCost scanBound 0 1 (width (data q)) (rationalVector q.c) := by
  obtain ⟨ha,hb,_⟩ := entries q.sys.A q.sys.b
  have he : length q.sys.A q.sys.b ≤ major 0 1 (width (data q)) := by
    simp only [width,data,major,pow_one,zero_add,one_mul]
    omega
  exact Axis.low_spec h (A:=q.sys.A) (b:=q.sys.b) rfl (fun i j => (ha i j).trans he)
    (fun i => (hb i).trans he) (plan (data q)) scanBound (scan_cost (data q)) q.c

def direct : Solver := fun q =>
  let z := if q.n ≤ 1 then low q else optimize q
  let r := project z.1
  (r,Equal324.move q.bits+q.n.size+2+z.2+r.bits)

theorem direct_correct : Correct direct := by
  intro q
  simp only [direct]
  split
  · rename_i h
    exact answers q (low_spec q h).1
  · exact correct q

theorem direct_time : ∃ p : Polynomial ℕ, Timed direct p := by
  obtain ⟨p,hp⟩ := full_spec
  let L (q : Query) := width (data q)
  let C (q : Query) := rationalVector q.c
  let S (q : Query) := L q + C q
  have hl : Rate S L := Rate.small fun _ => Nat.le_add_right ..
  have hc : Rate S C := Rate.small fun _ => Nat.le_add_left ..
  obtain ⟨u,hu⟩ := Axis.low_rate scanBound 0 1 hl hc
  refine ⟨Dense.bill (p+u)+X+2,fun q => ?_⟩
  have hw : q.n.size ≤ q.bits := by unfold Query.bits; omega
  have hlow := (hu q).trans (ChapterOneCheck.LP.poly_mono _ (input_size q).1)
  simp only [direct,Dense.bill,Equal324.move,eval_add,eval_mul,eval_comp,eval_X,eval_one,eval_ofNat]
  split
  · rename_i h
    have hz := (low_spec q h).2.trans hlow
    have hs : (project (low q).1).bits ≤ (low q).2 := axis_paid h _ _ _
    dsimp only at hz
    omega
  · have hz := (hp q).2
    have hs : (project (optimize q).1).bits ≤ (optimize q).2 := reply_size ..
    change Equal324.move q.bits + q.n.size + 2 + (optimize q).2 +
      (project (optimize q).1).bits + (project (optimize q).1).bits ≤ _
    unfold Equal324.move
    omega

end LPCalls.Dense.Fixed

namespace Equal324
open LPCalls

def direct (i : Input) := run Dense.Fixed.direct i.left i.right

theorem direct_spec : ∃ p : Polynomial ℕ, ∀ i : Input,
    ((direct i).yes = true ↔ region i.left = region i.right) ∧
    (direct i).calls = i.right.m+i.left.m ∧
    (direct i).total ≤ p.eval (bits i.left i.right) := by
  obtain ⟨p,h⟩ := Dense.Fixed.direct_time
  exact ⟨time p,fun i => exercise_3_24 Dense.Fixed.direct_correct h i.left i.right⟩

end Equal324
