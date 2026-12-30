/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap08.section_8_4.ch8_sec8_4_theorem_8_20.Combined.Delivered

/-! Materialize the ordered job list. A pattern is a shared pointer to a row
of the representative list. A position in a unary list controls recursion.
Slot counts are binary, with carries charged by Control.advance. -/
namespace CuttingStockProblem.Cells820.Assembly
open BitRun
variable {α : Type}

/-- Start with a single token and double by copying once per dimension. -/
def slots : List α → Work (List Unit)
  | [] => pure [()]
  | _::ds => do
    let t ← slots ds
    copyOnto t t

theorem slots_spec (ds : List α) :
    (slots ds).out.length = 2^ds.length ∧
    (slots ds).steps = 2 * 2^ds.length + 2*ds.length - 1 := by
  induction ds with
  | nil => exact ⟨rfl,rfl⟩
  | cons x ds ih =>
    simp only [slots,bind_out,copy_spec,List.length_append,bind_steps,copy_steps,
      ih.1,ih.2,List.length_cons,pow_succ]
    have := Nat.two_pow_pos ds.length
    omega

def inc (x : ℕ) : Work ℕ := ⟨(Control.advance x).1,(Control.advance x).2⟩

def indices : List Unit → ℕ → Work (List ℕ)
  | [],x => pure [x]
  | _::rest,x => do
    let y ← inc x
    let ys ← indices rest y
    return x::ys

lemma indices_eq (ts : List Unit) (x : ℕ) :
    (indices ts x).out = (List.range (ts.length+1)).map (x+·) := by
  induction ts generalizing x with
  | nil => simp [indices]
  | cons a ts ih =>
    have hx : (inc x).out = x+1 := (Control.advance_spec x x Nat.lt_two_pow_self).1
    simp only [indices,bind_out,pure_out,hx,ih,List.length_cons]
    rw [List.range_succ_eq_map (n:=ts.length+1)]
    simp [List.map_map,Function.comp_def]
    intros
    omega

lemma indices_steps (ts : List Unit) (x w : ℕ) (h : x + ts.length ≤ 2^w) :
    (indices ts x).steps ≤ 1 + ts.length*(w+4) := by
  induction ts generalizing x with
  | nil => simp [indices]
  | cons a ts ih =>
    rw [List.length_cons] at h
    obtain ⟨hv,hs⟩ := Control.advance_spec x w (by omega)
    have hi := ih (x+1) (by omega)
    simp only [indices,bind_steps,pure_steps,inc,hv,List.length_cons,Nat.succ_mul]
    omega

def prefixes (r : List α) : List Unit → Work (List (List α))
  | [] => pure [[]]
  | _::ts => do
    let l ← prefixes r ts
    let rows ← expand (fun t => visit (fun x => pure (x::t)) r) l
    return []::rows

theorem prefixes_spec (r : List α) (ts : List Unit) :
    (prefixes r ts).out = plans r ts.length ∧
    (prefixes r ts).steps = generation r.length ts.length := by
  induction ts with
  | nil => exact ⟨rfl,rfl⟩
  | cons a ts ih =>
    constructor
    · simp only [prefixes,bind_out,pure_out,expand_spec,visit_spec,ih.1,plans]
    · simp only [prefixes,bind_steps,pure_steps,cartesian_steps,ih.1,ih.2,plans_length,
        generation]
      omega

lemma generation_upper (r k : ℕ) :
    testCount r k ≤ (r+1)^k ∧ generation r k ≤ (14*k+1)*(r+1)^k := by
  induction k with
  | zero => simp [generation,testCount]
  | succ k ih =>
    have hp : 1 ≤ (r+1)^k := Nat.one_le_pow _ _ (by omega)
    rw [generation,testCount,pow_succ]
    constructor
    · rw [Nat.mul_succ]
      exact Nat.add_le_add (Nat.mul_le_mul_right _ ih.1) hp
    · refine (Nat.add_le_add (Nat.add_le_add ih.2 (Nat.mul_le_mul_right (6*r+4) ih.1)) (le_refl 4)).trans ?_
      nlinarith [Nat.zero_le (k * (r+1)^k * r),Nat.zero_le ((r+1)^k * r)]

end CuttingStockProblem.Cells820.Assembly
