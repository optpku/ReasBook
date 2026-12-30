/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap08.section_8_4.ch8_sec8_4_theorem_8_20.Packing.Rows

namespace CuttingStockProblem.Cells820.Packing
open BitRun FlatnessBits

def unitLine (ks : List Key) (i : Key) : Work Line := do
  let v ← visit (fun k => do
    let h ← sameKey i k
    return if h then (true,[true]) else (false,[])) ks
  return (v,false,[])

def build (a : Source) : Work (List Column × List Line) := do
  let cs ← columnsOf a
  let ks ← ids cs
  let nonneg ← visit (unitLine ks) ks
  let rs ← body a cs
  return (cs,← copyOnto rs nonneg)

open Dense
variable {m : ℕ} (p : CuttingStockProblem m) (q : Job p) (B : ℕ)

abbrev height := dim p q + (systemRows p q B).length
def coefficients := mat (number p q) (systemRows p q B)
def bounds := rhs (dim p q) (systemRows p q B)

def denseLine (i : Fin (height p q B)) : Line :=
  (List.ofFn fun j => reprZ (coefficients p q B i j).num, reprZ (bounds p q B i).num)

lemma upper_row (i : Fin (dim p q)) :
    denseLine p q B (Fin.castAdd _ i) =
    (unitLine (List.ofFn fun j : Fin (dim p q) => key j.val) (key i.val)).out := by
  have e : (finSumFinEquiv.symm (Fin.castAdd (systemRows p q B).length i)) = Sum.inl i :=
    finSumFinEquiv.symm_apply_eq.mpr rfl
  simp only [denseLine,coefficients,mat,Matrix.of_apply,A,bounds,rhs,e,Sum.elim_inl,
    unitLine,bind_out,pure_out,visit_spec,List.map_ofFn,Function.comp_def,same_eq,decide_eq_true_eq]
  congr 1
  · apply congrArg List.ofFn
    funext j
    by_cases h : i = j
    · subst j; simp only [if_true]; decide
    · simp only [if_neg (Ne.symm h),if_neg (show i.val ≠ j.val from fun v => h (Fin.ext v))]
      decide

lemma lower_row (i : Fin (systemRows p q B).length) :
    denseLine p q B (Fin.natAdd _ i) = realize p q ((systemRows p q B).get i) := by
  have e : (finSumFinEquiv.symm (Fin.natAdd (dim p q) i)) = Sum.inr i :=
    finSumFinEquiv.symm_apply_eq.mpr rfl
  simp only [denseLine,coefficients,mat,Matrix.of_apply,A,bounds,rhs,e,Sum.elim_inr,
    realize,Rat.num_intCast]

theorem build_eq : (build (source p q B)).out =
    (order p q,List.ofFn (denseLine p q B)) := by
  simp only [build,bind_out,pure_out,columns_ok,ids_spec (order_length p q),copy_spec,
    body_eq,visit_spec,List.map_ofFn,Function.comp_def]
  conv => rhs; arg 2; rw [List.ofFn_add]
  have u (i : Fin (dim p q)) : denseLine p q B (Fin.castLE (Nat.le_add_right ..) i) =
      (unitLine (List.ofFn fun j : Fin (dim p q) => key j.val) (key i.val)).out :=
    upper_row p q B i
  simp only [u,lower_row]
  conv => lhs; arg 2; arg 2; arg 2; rw [← List.ofFn_get (systemRows p q B)]
  rw [List.map_ofFn]
  rfl

theorem integral (i : Fin (height p q B)) :
    (∀ j, (coefficients p q B i j).den = 1) ∧ (bounds p q B i).den = 1 := by
  simp only [coefficients,mat,A,Matrix.of_apply,bounds,rhs]
  cases finSumFinEquiv.symm i with
  | inl r =>
    constructor
    · intro j; change (if j = r then (-1:ℚ) else 0).den = 1
      split <;> decide
    · rfl
  | inr r => simp

end CuttingStockProblem.Cells820.Packing
