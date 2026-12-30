/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap08.section_8_4.ch8_sec8_4_theorem_8_20.BoxPacket.Rows

namespace CuttingStockProblem.Cells820.BoxPacket
open BitRun FlatnessBits Packing Windows

open Dense
variable {m : ℕ} (p : CuttingStockProblem m) (a : Window p)

abbrev size := m+1+(Windows.rows p a).length
def matrix := mat (finSuccEquiv m).symm (Windows.rows p a)
def rightSide := rhs (m+1) (Windows.rows p a)

def rowData (i : Fin (size p a)) : Line :=
  (List.ofFn fun j => reprZ (matrix p a i j).num, reprZ (rightSide p a i).num)

lemma identity_row (i : Fin (m+1)) :
    rowData p a (Fin.castAdd _ i) =
      (unitLine (keys (m+1)) (Packing.key i.val)).out := by
  have e : (finSumFinEquiv.symm (Fin.castAdd (Windows.rows p a).length i)) = Sum.inl i :=
    finSumFinEquiv.symm_apply_eq.mpr rfl
  simp only [rowData,matrix,mat,Matrix.of_apply,A,rightSide,rhs,e,Sum.elim_inl,keys,
    unitLine,bind_out,pure_out,visit_spec,List.map_ofFn,Function.comp_def,Packing.same_eq,
    decide_eq_true_eq]
  congr 1
  apply congrArg List.ofFn
  funext j
  by_cases h : i = j
  · subst j; simp only [if_true]; decide
  · simp only [if_neg (Ne.symm h),if_neg (show i.val ≠ j.val from fun v => h (Fin.ext v))]
    decide

lemma constraint_row (i : Fin (Windows.rows p a).length) :
    rowData p a (Fin.natAdd _ i) = present ((Windows.rows p a).get i) := by
  have e : (finSumFinEquiv.symm (Fin.natAdd (m+1) i)) = Sum.inr i :=
    finSumFinEquiv.symm_apply_eq.mpr rfl
  simp only [rowData,matrix,mat,Matrix.of_apply,A,rightSide,rhs,e,Sum.elim_inr,
    present,Rat.num_intCast,Equiv.symm_symm]

theorem assemble_eq : (assemble (BitRun.input p) (endpoints p a)).out =
    (columns p,List.ofFn (rowData p a)) := by
  rw [assembled]
  conv => rhs; arg 2; rw [List.ofFn_add]
  have u (i : Fin (m+1)) : rowData p a (Fin.castLE (Nat.le_add_right ..) i) =
      (unitLine (keys (m+1)) (Packing.key i.val)).out := identity_row p a i
  simp only [u,constraint_row]
  conv => lhs; arg 2; arg 2; arg 2; rw [← List.ofFn_get (Windows.rows p a)]
  simp only [initials,keys,visit_spec,List.map_ofFn,Function.comp_def]

lemma denominator (i : Fin (size p a)) :
    (∀ j, (matrix p a i j).den = 1) ∧ (rightSide p a i).den = 1 := by
  simp only [matrix,mat,A,Matrix.of_apply,rightSide,rhs]
  cases finSumFinEquiv.symm i with
  | inl r =>
    constructor
    · intro j; change (if j = r then (-1:ℚ) else 0).den = 1
      split <;> decide
    · rfl
  | inr r => simp

lemma matrix_bits :
    (expand (fun r : Line => expand scalar r.1) (List.ofFn (rowData p a))).out =
      (List.ofFn fun i => matrix p a i).flatMap rationals := by
  simp only [expand_spec,List.flatMap_def,List.map_ofFn,Function.comp_def,rowData,rationals]
  have h (i j) := scalar_eq _ ((denominator p a i).1 j)
  simp only [h]

lemma right_bits :
    (expand (fun r : Line => scalar r.2) (List.ofFn (rowData p a))).out =
      rationals (rightSide p a) := by
  simp only [expand_spec,List.flatMap_def,List.map_ofFn,Function.comp_def,rowData,rationals]
  have h (i) := scalar_eq _ (denominator p a i).2
  simp only [h]

theorem encode_eq : (encode (BitRun.input p) (endpoints p a)).out = Windows.payload p a := by
  have hn : (columns p).length = m+1 := List.length_ofFn
  simp only [encode,bind_out,assemble_eq,serialize,count_ok,hn,List.length_ofFn,
    matrix_bits,right_bits,copy_spec,field_eq]
  simp only [Windows.payload,system,List.append_assoc,matrix,rightSide,size]

theorem transmit_eq : (transmit (BitRun.input p) (endpoints p a)).out = Windows.payload p a := by
  rw [transmit,bind_out,encode_eq]
  exact (transfer_spec _).1

theorem transmit_steps :
    (transmit (BitRun.input p) (endpoints p a)).steps =
      (encode (BitRun.input p) (endpoints p a)).steps + (2*(Windows.payload p a).length+2)+1 := by
  rw [transmit,bind_steps,encode_eq,(transfer_spec _).2.1]

end CuttingStockProblem.Cells820.BoxPacket
