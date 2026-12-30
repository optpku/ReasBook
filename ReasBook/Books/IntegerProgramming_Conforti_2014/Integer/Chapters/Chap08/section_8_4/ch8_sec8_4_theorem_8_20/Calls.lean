/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap08.section_8_4.ch8_sec8_4_theorem_8_20.Systems
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_Compatibility

namespace CuttingStockProblem.Cells820
open FlatnessBits Dense

/-- Finitely represented instruction list and polynomial deadline. -/
structure Kernel where
  code : Program
  terms : List (ℕ × ℕ)

def Kernel.fuel (e : Kernel) (L : ℕ) :=
  (e.terms.map (fun t => t.2 * L^t.1)).sum

def Kernel.certified (e : Kernel) (n : ℕ) : Prop :=
  ∃ s : Solver, FeasibilityCorrect s n ∧ e.code = s.code ∧ ∀ L, e.fuel L = s.bound.eval L

theorem kernel_exists (n : ℕ) : ∃ e : Kernel, e.certified n := by
  classical
  obtain ⟨s,h⟩ := FixedChapterNine.exercise_9_10 n
  refine ⟨⟨s.code,s.bound.support.toList.map fun j => (j,s.bound.coeff j)⟩,s,h,rfl,?_⟩
  intro L
  simp only [Kernel.fuel,List.map_map,Function.comp_def]
  rw [← List.sum_toFinset _ s.bound.support.nodup_toList,Finset.toList_toFinset]
  exact Polynomial.eval_eq_sum.symm

variable {m : ℕ} (p : CuttingStockProblem m) (q : Job p)

def payload (B : ℕ) :=
  system (mat (number p q) (systemRows p q B)) (rhs (dim p q) (systemRows p q B))

def back (B : ℕ) (v : Fin (dim p q) → ℤ) : Option p.Table :=
  let x := fun i => (v (number p q i)).toNat
  if h : Rows p q B (left p q x) (right p q x) then
    some (recover p q (left p q x) (right p q x) h.1)
  else none

def parse (B : ℕ) : Bits → Option (Option p.Table)
  | [true] => some none
  | false :: xs => do
    let (v,[]) ← LegacyPolytope.readVector (dim p q) xs | none
    let t ← back p q B v
    return some t
  | _ => none

/-- The outer none denotes a failed call, the inner none denotes an
infeasible system. The number is the instruction count of the ILP kernel. -/
def call (B : ℕ) (e : Kernel) : Option (Option p.Table × ℕ) := do
  let bits := payload p q B
  let (out,k) ← FlatnessBits.run e.code bits (e.fuel bits.length)
  let a ← parse p q B out
  return (a,k)

def Good (B : ℕ) (t : p.Table) : Prop :=
  ExactDemand p.demand (p.tableUsage t) ∧ (p.tableUsage t).objective ≤ B

def Answer (B : ℕ) : Option p.Table → Prop
  | some t => Good p B t
  | none => ¬ contains_integral_point (K (number p q) (systemRows p q B))

theorem call_spec (B : ℕ) (e : Kernel) (he : e.certified (dim p q)) :
    ∃ a k, call p q B e = some (a,k) ∧ 0 < k ∧
      k ≤ e.fuel (payload p q B).length ∧ Answer p q B a := by
  obtain ⟨s,hc,he,hf⟩ := he
  rcases hc (mat (number p q) (systemRows p q B)) (rhs (dim p q) (systemRows p q B)) with
    ⟨z,hz⟩|⟨hn,hn'⟩
  · obtain ⟨k,hk,hl,hb⟩ := Solver.measured hz
    have hv := read_solution p q B z.val z.property
    let x := fun i => (z.val (number p q i)).toNat
    let t := recover p q (left p q x) (right p q x) hv.1
    have ht : back p q B z.val = some t := by simp only [back,dif_pos hv,t,x]
    have hread : LegacyPolytope.readVector (dim p q) (vector z.val) = some (z.val,[]) :=
      by simpa using LegacyPolytope.readVector_vector z.val []
    refine ⟨some t,k,?_,(Nat.zero_le _).trans_lt hl,?_,recover_spec p q B _ _ hv⟩
    · simp [call,payload,he,hf,hk,parse,hread,ht]
    · rw [hf]; exact hb
  · obtain ⟨k,hk,hl,hb⟩ := Solver.measured hn'
    refine ⟨none,k,?_,(Nat.zero_le _).trans_lt hl,?_,hn⟩
    · simp [call,payload,he,hf,hk,parse]
    · rw [hf]; exact hb

end CuttingStockProblem.Cells820
