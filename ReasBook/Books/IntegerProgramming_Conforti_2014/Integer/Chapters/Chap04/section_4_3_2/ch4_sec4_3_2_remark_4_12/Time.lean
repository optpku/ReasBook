/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap04.section_4_3_2.ch4_sec4_3_2_remark_4_12.Encoding

/-! Accounting for the initial optimization and each attempted restriction.
The solver work is accumulated independently of the answer tags. -/
namespace Path412
open LPCalls ChapterOneCheck EncodingSize Polynomial

lemma threshold_cost {v : ℚ} {r : Reply} {u : ℕ} (hv : rational v ≤ u+2)
    (hr : r.bits ≤ u) : (threshold v r).2 ≤ QueryBits.bound (u+u+2)+3 := by
  cases r with
  | empty | unbounded => simp only [threshold]; omega
  | optimum z =>
    change rational z + 2 ≤ u at hr
    exact Nat.add_le_add ((QueryBits.lt_cost_le ..).trans
      (QueryBits.bound_mono (by omega))) le_rfl

lemma target_size (r : Reply) : rational (target r) ≤ r.bits + 2 := by
  cases r with
  | empty | unbounded => exact (by decide : rational 0 ≤ 2+2)
  | optimum v => simp only [Reply.bits,target]; omega

def visit (b u : ℕ) :=
  build b + u + (QueryBits.bound (u+u+2)+3) + Equal324.move b

variable (d : Net) {p : Polynomial ℕ} {solve : Solver}

/-- The count is independent of any contract about the solver. -/
lemma prune_calls (s : Solver) (v : ℚ) (l : List (Fin d.m)) :
    (prune d s v l).calls = l.length := by
  induction l with
  | nil => rfl
  | cons i l ih => simp only [prune,List.length_cons,ih]

theorem calls (s : Solver) : (run d s).calls = d.m+1 := by
  simp only [run,prune_calls,List.length_finRange]

lemma prune_cost (ht : Timed solve p) (v : ℚ)
    (hv : rational v ≤ p.eval (width (bits d))+2) (l : List (Fin d.m)) :
    let b := bits d
    let u := p.eval (width b)
    let s := prune d solve v l
    s.solver ≤ l.length*u ∧ s.other ≤ d.m+1+l.length*visit b u := by
  induction l with
  | nil => simp [prune]
  | cons i l ih =>
    let w := mark d (prune d solve v l).excluded i
    let z := solve (query d w)
    let u := p.eval (width (bits d))
    have h : z.2+z.1.bits ≤ u := subroutine d w ht
    have hs : z.2 ≤ u := (Nat.le_add_right ..).trans h
    have hr : z.1.bits ≤ u := (Nat.le_add_left ..).trans h
    have e := threshold_cost hv hr
    have a := build_cost d w
    dsimp only [prune,List.length_cons]
    rw [Nat.succ_mul,Nat.succ_mul]
    refine ⟨Nat.add_le_add ih.1 hs,?_⟩
    unfold visit at *
    unfold z w u at *
    omega

theorem cost (ht : Timed solve p) :
    let b := bits d
    let u := p.eval (width b)
    let y := run d solve
    y.solver ≤ (d.m+1)*u ∧ y.other ≤ d.m+1+(d.m+1)*visit b u := by
  let z := solve (query d (blank d))
  let u := p.eval (width (bits d))
  have h : z.2 + z.1.bits ≤ u := subroutine d _ ht
  have hr : z.1.bits ≤ u := (Nat.le_add_left ..).trans h
  have hv := (target_size z.1).trans (Nat.add_le_add hr le_rfl)
  have a := prune_cost d ht _ hv (List.finRange d.m)
  simp only [List.length_finRange] at a
  dsimp only [run]
  rw [Nat.succ_mul,Nat.succ_mul]
  refine ⟨Nat.add_le_add a.1 ((Nat.le_add_right ..).trans h),?_⟩
  have g := build_cost d (blank d)
  unfold visit at *
  unfold z u at *
  omega

noncomputable def time (p : Polynomial ℕ) : Polynomial ℕ :=
  let t := 2*(X+3)
  let u := p.comp ((4*t+2)^3+X+2)
  let scan := (X+1)*(8*X+12)
  let a := (4*t+1)*(X+1)*scan
  let step := a+u+(100*(u+u+2+3)^4+3)+scan
  (X+1)*u + (X+1+(X+1)*step)

theorem remark_4_12 (g : Given d) (hc : Correct solve) (ht : Timed solve p) :
    (∃ q, (graph d).IsShortestStPath q ∧ ∀ a, (run d solve).arcs.get a = true ↔ a ∈ q) ∧
    (run d solve).calls = d.m+1 ∧
    (run d solve).solver + (run d solve).other ≤ (time p).eval (bits d) := by
  refine ⟨correct d g hc,calls d solve,?_⟩
  have h := cost d ht
  have ha := Nat.add_le_add (arc_bound d) (le_refl 1)
  have b := Nat.add_le_add (h.1.trans (Nat.mul_le_mul_right _ ha))
    (h.2.trans (Nat.add_le_add ha (Nat.mul_le_mul_right _ ha)))
  simpa only [time,eval_add,eval_mul,eval_pow,eval_X,eval_one,eval_ofNat,eval_comp,
    visit,build,width,side,Equal324.move,QueryBits.bound] using b

end Path412
