/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap08.section_8_4.ch8_sec8_4_theorem_8_20.Assembly.Lists

namespace CuttingStockProblem.Cells820.Assembly
open BitRun

def repeatSlots (ds : List ℕ) (xs : List Unit) :=
  expand (fun _ => pure xs) (0::0::ds)

lemma repeat_spec (ds : List ℕ) (xs : List Unit) :
    (repeatSlots ds xs).out.length = (ds.length+2)*xs.length ∧
    (repeatSlots ds xs).steps = 1+(ds.length+2)*(1+2*xs.length+3) := by
  constructor
  · simp [repeatSlots,List.length_flatMap,List.map_const',List.sum_replicate]
    ring
  · exact expand_steps _ _ 1 xs.length (fun _ => ⟨rfl,rfl⟩)

/-- The length of the demand list supplies the dimension. Only its spine is read. -/
def build {α : Type} (ds : List ℕ) (r : List α) : Work (List (List α × ℕ)) := do
  let xs ← slots ds
  let ys ← repeatSlots ds xs
  let hs ← indices xs 0
  let ts ← prefixes r ys
  expand (fun t => visit (fun h => pure (t,h)) hs) ts

variable {m : ℕ} (p : CuttingStockProblem m) (L : p.Plan)

theorem build_eq :
    (build (List.ofFn p.demand) L).out = Transfer.jobs p L := by
  simp only [build,bind_out,expand_spec,visit_spec,pure_out,(prefixes_spec _ _).1,
    (repeat_spec _ _).1,(slots_spec _).1,indices_eq,List.length_ofFn,Nat.zero_add]
  simp [Transfer.jobs]

def listCap (m r : ℕ) := 64 * ((m+2)*2^m) * (r+1)^((m+2)*2^m)

lemma list_arithmetic (u v r idx : ℕ) (hv : 1 ≤ v) (hi : idx ≤ 1+v*(u+4)) :
    (2*v + 2*u - 1) + ((1+(u+2)*(1+2*v+3)) +
      (idx + (generation r ((u+2)*v) +
        (1+testCount r ((u+2)*v)*(6*(v+1)+4)) + 1) + 1) + 1) + 1 ≤
      64 * ((u+2)*v) * (r+1)^((u+2)*v) := by
  let k := (u+2)*v
  let n := (r+1)^k
  have hn : 1 ≤ n := Nat.one_le_pow _ _ (by omega)
  have hk : u+2 ≤ k := Nat.le_mul_of_pos_right _ hv
  have hm : 2*v ≤ k := Nat.mul_le_mul_right _ (by omega)
  have hp : k ≤ k*n := Nat.le_mul_of_pos_right _ hn
  have hq : n ≤ k*n := Nat.le_mul_of_pos_left _ (by omega)
  have hx : 6*(v+1)+4 ≤ 8*k := by omega
  have hc : testCount r k * (6*(v+1)+4) ≤ 8*(k*n) :=
    (Nat.mul_le_mul (generation_upper r k).1 hx).trans_eq (by unfold n; ring)
  have hg : generation r k ≤ 14*(k*n)+n :=
    (generation_upper r k).2.trans_eq (by unfold n; ring)
  have hi' : idx ≤ 1+k+2*v := by unfold k; nlinarith
  have hy : 1+(u+2)*(1+2*v+3) = 1+2*k+4*(u+2) := by unfold k; ring
  rw [hy,Nat.mul_assoc 64]
  change _ ≤ 64*(k*n)
  dsimp only [n,k] at *
  omega

lemma build_steps {α : Type} (ds : List ℕ) (r : List α) :
    (build ds r).steps ≤ listCap ds.length r.length := by
  have hi := indices_steps (slots ds).out 0 ds.length (by rw [(slots_spec ds).1,Nat.zero_add])
  rw [(slots_spec ds).1] at hi
  simp only [build,bind_steps,cartesian_steps,(prefixes_spec _ _).2,(prefixes_spec _ _).1,
    plans_length,(repeat_spec _ _).1,(repeat_spec _ _).2,indices_eq,List.length_map,
    List.length_range,(slots_spec _).1,(slots_spec _).2]
  exact list_arithmetic _ _ _ _ (Nat.two_pow_pos _) hi

end CuttingStockProblem.Cells820.Assembly
