/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap08.section_8_4.ch8_sec8_4_theorem_8_20.BoxPacket.Data

namespace CuttingStockProblem.Cells820.BoxPacket
open BitRun FlatnessBits Packing Windows

def keys (n : ℕ) := List.ofFn fun i : Fin n => Packing.key i.val

variable {m : ℕ} (p : CuttingStockProblem m) (a : Window p)

lemma facets_eq (i : Fin (m+1)) :
    (facets (keys (m+1)) (Packing.key i.val,interval p a (finSuccEquiv m i))).out =
      (Windows.bounds p a (finSuccEquiv m i)).map present := by
  simp only [facets,unitLine,keys,interval,bind_out,pure_out,visit_spec,List.map_ofFn,
    Function.comp_def,Packing.same_eq,decide_eq_true_eq,negative,Windows.bounds,List.map_cons,
    List.map_nil,present,reprN]
  congr 1
  · congr 1
    apply congrArg List.ofFn
    funext j
    by_cases h : i = j
    · subst j; simp only [coeff,if_true]; decide
    · simp only [coeff,Equiv.apply_eq_iff_eq,if_neg (Ne.symm h),
        if_neg (show i.val ≠ j.val from fun v => h (Fin.ext v))]
      decide
  · congr 1
    congr 1
    apply congrArg List.ofFn
    funext j
    by_cases h : i = j
    · subst j; simp only [coeff,if_true]; decide
    · simp only [coeff,Equiv.apply_eq_iff_eq,if_neg (Ne.symm h),
        if_neg (show i.val ≠ j.val from fun v => h (Fin.ext v))]
      decide

lemma sides_eq :
    (copyOnto (pair (columns p) ([],p.stockWidth.bits)).out
      (expand (facets (keys (m+1))) (mark [] (endpoints p a)).out).out).out =
        (rows p a).map present := by
  rw [copy_spec,balance_eq,endpoints,marks,Windows.rows,List.map_append,List.map_flatMap]
  simp only [expand_spec,List.finRange,List.flatMap_def,List.map_ofFn,Function.comp_def,
    facets_eq]

def initials (n : ℕ) := (visit (unitLine (keys n)) (keys n)).out

theorem assembled :
    (assemble (BitRun.input p) (endpoints p a)).out =
      (columns p,initials (m+1) ++ (rows p a).map present) := by
  have h : (ids (endpoints p a)).out = keys (m+1) := ids_spec List.length_ofFn
  simp only [assemble,bind_out,pure_out,material_eq,h]
  rw [sides_eq,copy_spec]; rfl

end CuttingStockProblem.Cells820.BoxPacket
