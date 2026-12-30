/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_ChainRun

/-! Replace two successive machine invocations by a single finite program
and account for all movement of the intermediate bit string. -/
namespace FlatnessBits.ProgramChain
open Polynomial

theorem execute_chain {p q : Program} {x y z : Bits} {a b f g : ℕ}
    (hp : run p x f = some (y, a)) (hq : run q y g = some (z, b)) :
    ∃ t, run (chain p q) x (g+t+1) = some (z,b+t+1) ∧ t ≤ allowance x.length a := by
  obtain ⟨t,ht,hb⟩ := simulate q hp
  have he : execute (chain p q) g (state (base p.length) y []) = some (z,b) := by
    have hx := (relocated (preamble p) q { left := y } g).trans hq
    rw [show move (preamble p).length { left := y } = state (base p.length) y [] by
      simp [move,state,size]] at hx
    exact hx
  have hs : Steps (chain p q) { left := x } (encode { left := x }) 1 :=
    step (i := .push true false (base 0)) rfl rfl stop
  exact ⟨t,hs (ht he),hb⟩

theorem allowance_mono {l a b : ℕ} (h : a ≤ b) : allowance l a ≤ allowance l b :=
  Nat.mul_le_mul h (by omega)

noncomputable def budget (p q : Polynomial ℕ) :=
  q.comp p + p * (8*(X+p)+5) + 1

theorem budget_eval (p q : Polynomial ℕ) (n : ℕ) :
    (budget p q).eval n = q.eval (p.eval n) + allowance n (p.eval n) + 1 := by
  simp only [budget,allowance,eval_add,eval_comp,eval_mul,eval_X,eval_ofNat,eval_one]

noncomputable def compose (p q : Solver) : Solver :=
  ⟨chain p.code q.code,budget p.bound q.bound⟩

theorem produces {p q : Solver} {x y z : Bits}
    (hp : p.Produces x y) (hq : q.Produces y z) : (compose p q).Produces x z := by
  obtain ⟨a,ha,hl,ht⟩ := Solver.measured hp
  obtain ⟨b,hb⟩ := hq
  obtain ⟨t,he,hbound⟩ := execute_chain ha hb
  refine ⟨_,run_mono he ?_⟩
  rw [compose,budget_eval]
  exact Nat.add_le_add_right (Nat.add_le_add (evalMono _ (hl.le.trans ht))
    (hbound.trans (allowance_mono ht))) 1

theorem pipeline {s : Pipeline} {x z : Bits} (h : s.Produces x z) :
    Produces (chain s.first.code s.second.code) x z
      (s.bound.eval x.length + allowance x.length (s.bound.eval x.length) + 1) := by
  obtain ⟨c,hc⟩ := h
  obtain ⟨y,a,b,ha,hb,he,_,_,hcost⟩ := Pipeline.trace hc
  obtain ⟨t,ht,hl⟩ := execute_chain ha hb
  exact ⟨_,run_mono ht (Nat.add_le_add_right (Nat.add_le_add (Nat.sub_le _ _)
    (hl.trans (allowance_mono (show a ≤ s.bound.eval x.length by omega)))) 1)⟩

end FlatnessBits.ProgramChain
