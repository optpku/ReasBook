/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap03.section_3_18.ch3_sec3_18_exercise_3_24.FixedPhases

/-! No parameter extraction or choice occurs in the executable code.
The two numerical phases are fixed even before the LP dimension. -/
namespace LPCalls.Dense.Fixed
open EncodingSize EllipsoidCut EllipsoidCut.Grid Polynomial
open EllipsoidCut.Grid.Objective
open EllipsoidCut.Grid.Opaque (high_rate highCost)

def optimize (q : Query) := full primal recession q
def solve : Solver := solver primal recession

theorem full_spec : ∃ p : Polynomial ℕ, ∀ q : Query,
    Axis.Correct (region q.sys) q.c (optimize q).1 ∧
      (optimize q).2 ≤ p.eval (2*q.bits) := by
  obtain ⟨σ,ha⟩ := primal_ok
  obtain ⟨τ,hb⟩ := recession_ok
  obtain ⟨ρ,hρ⟩ := high_rate (ι:=Query) (L:=fun q => width (data q))
    (C:=fun q => rationalVector q.c) σ τ
  refine ⟨ρ,fun q => ?_⟩
  let i := data q
  have hu := (hρ q).trans (ChapterOneCheck.LP.poly_mono ρ (input_size q).1)
  obtain ⟨hv,hc⟩ := ha i q.c
  change Axis.Correct (constraints i) q.c
      (Objective.optimize primal recession (width i) (scanner i) q.c).1 ∧
    (Objective.optimize primal recession (width i) (scanner i) q.c).2 ≤ _
  cases he : (first primal (width i) (scanner i) q.c).1 with
  | none =>
    rw [he] at hv
    have he' : constraints i = ∅ := Set.not_nonempty_iff_eq_empty.mp fun hp =>
      Set.not_nonempty_iff_eq_empty.mpr hv ((radius i).nonempty hp)
    simp only [Objective.optimize,he]
    exact ⟨he',(Nat.add_le_add_left hc _).trans
      ((Nat.le_add_right ..).trans ((Nat.le_add_right ..).trans hu))⟩
  | some y =>
    obtain ⟨x,v⟩ := y
    rw [he] at hv
    let j : Hit := ⟨i,q.c,x,v,he⟩
    obtain ⟨⟨d,t,hd,ho⟩,hw⟩ := hb j q.c
    obtain ⟨hey,hty⟩ := both (b:=recession) (radius i) he hv hc hd ho hw
    exact ⟨hey,hty.trans hu⟩

theorem correct : Correct solve := by
  obtain ⟨_,h⟩ := full_spec
  exact fun q => answers q (h q).1

theorem time : ∃ p : Polynomial ℕ, Timed solve p := by
  obtain ⟨p,h⟩ := full_spec
  refine ⟨Dense.bill p,fun q => ?_⟩
  have ht := (h q).2
  have hs := reply_size primal recession q
  unfold optimize at ht
  simp only [solve,solver,Equal324.move,Dense.bill,eval_add,eval_mul,eval_comp,eval_X,eval_one,eval_ofNat]
  omega

end LPCalls.Dense.Fixed

namespace Equal324
open LPCalls Polynomial

def algorithm (i : Input) := execute Dense.Fixed.primal Dense.Fixed.recession i

theorem algorithm_spec : ∃ p : Polynomial ℕ, ∀ i : Input,
    ((algorithm i).yes = true ↔ region i.left = region i.right) ∧
    (algorithm i).calls = i.right.m+i.left.m ∧
    (algorithm i).total ≤ p.eval (bits i.left i.right) := by
  obtain ⟨p,h⟩ := Dense.Fixed.time
  exact ⟨time p,of_dense Dense.Fixed.correct h⟩

end Equal324
