/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap07.section_7_5.ch7_sec7_5_theorem_7_26.SlackBody

/-! Rewrite the scan itself, without passing a row list to the converter.
At each node read its coefficients, prepend -1, and write the test and cut. -/
namespace EllipsoidCut.Grid.Slack
open EncodingSize FixedQuery
open Homogeneous
open scoped Matrix
variable {n m : ℕ}

def rewriteRows : Plan n → Plan (n+1) × ℕ
  | .emit _ => (.emit .inside,2)
  | .test a b _ next =>
    let z := rewriteRows next
    (addRow (row a) b z.1,z.2+3*(rationalVector a+rational b+5))

def convert (p : Plan n) : Plan (n+1) × ℕ :=
  let z := rewriteRows p
  (addRow (low n) 0 (addRow (high n) 1 z.1),z.2+12*(n+4))

lemma rewrite_eq (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)
    (l : List (Fin m)) :
    (rewriteRows (rows A b l)).1 =
      rows (matrix A) (right b) ((l.map Fin.succ).map Fin.succ) := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    simp only [rows,rewriteRows,List.map_cons,ih,addRow]
    have h : matrix A i.succ.succ = row (A i) := by
      funext j
      simp [matrix]
    simp [h,right]

lemma convert_eq (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ) :
    (convert (table A b)).1 = table (matrix A) (right b) := by
  simp only [convert,table,rewrite_eq,List.finRange_succ (n:=m+1),List.finRange_succ (n:=m),
    List.map_cons,rows,addRow]
  have h0 : matrix A 0 = low n := by funext j; simp [matrix]
  have h1 : matrix A (Fin.succ 0) = high n := by funext j; simp [matrix]
  rw [h0,h1]
  simp [right]

def buildCost (n U : ℕ) := 2+U*(3*(U+U+5))+12*(n+4)

lemma convert_le {A : Matrix (Fin m) (Fin n) ℚ} {b : Fin m → ℚ} {U : ℕ}
    (hm : m ≤ U) (ha : ∀ i j, rational (A i j) ≤ U) (hb : ∀ i, rational (b i) ≤ U) :
    (convert (table A b)).2 ≤ buildCost n (n*U+U) := by
  let R := n*U+U
  have hle : U ≤ R := Nat.le_add_left _ _
  have aux (l : List (Fin m)) :
      (rewriteRows (rows A b l)).2 ≤ 2+l.length*(3*(R+R+5)) := by
    induction l with
    | nil => simp [rewriteRows,rows]
    | cons i l ih =>
      rw [List.length_cons,Nat.succ_mul,← add_assoc]
      have hw : rationalVector (A i)+rational (b i) ≤ R+R :=
        Nat.add_le_add ((vec_le (ha i)).trans (Nat.le_add_right _ _)) ((hb i).trans hle)
      exact Nat.add_le_add ih (Nat.mul_le_mul_left _ (Nat.add_le_add_right hw _))
  have h := aux (List.finRange m)
  rw [List.length_finRange] at h
  exact Nat.add_le_add_right (h.trans (Nat.add_le_add_left
    (Nat.mul_le_mul_right _ (hm.trans hle)) _)) _

lemma lifted_bits {A : Matrix (Fin m) (Fin n) ℚ} {b : Fin m → ℚ} {U : ℕ}
    (ha : ∀ i j, rational (A i j) ≤ U) (hb : ∀ i, rational (b i) ≤ U) :
    (∀ i j, rational (matrix A i j) ≤ U+3) ∧ ∀ i, rational (right b i) ≤ U+3 := by
  simp only [Fin.forall_fin_succ,matrix,Matrix.of_apply,low,high,row,right,
    Fin.cons_zero,Fin.cons_succ,Pi.zero_apply]
  have h0 : rational 0 = 2 := by decide
  have h1 : rational 1 = 3 := by decide
  have h2 : rational (-1) = 3 := by decide
  simp only [h0,h1,h2]
  grind

def runCost (n U Q : ℕ) :=
  let W := U+3
  (U+2)*rowOverhead (Q+(n+1)*W+W)+1

lemma run_le {A : Matrix (Fin m) (Fin n) ℚ} {b : Fin m → ℚ} {U : ℕ}
    (hm : m ≤ U) (ha : ∀ i j, rational (A i j) ≤ U) (hb : ∀ i, rational (b i) ≤ U)
    (q : Vec (n+1)) :
    ((convert (table A b)).1.run q).2 ≤ runCost n U (rationalVector q) := by
  rw [convert_eq]
  obtain ⟨hw,hv⟩ := lifted_bits ha hb
  let W := rowOverhead (rationalVector q+(n+1)*(U+3)+(U+3))
  have aux (l : List (Fin (m+2))) :
      ((rows (matrix A) (right b) l).run q).2 ≤ l.length*W+1 := by
    induction l with
    | nil => simp [rows,Plan.run,Action.write]
    | cons i is ih =>
      have h := addRow_cost (rows (matrix A) (right b) is) (matrix A i) (right b i) q
      have ht := vec_le (hw i)
      have hu := hv i
      have hrow : rowOverhead (rationalVector q+rationalVector (matrix A i)+rational (right b i))
          ≤ W := by
        unfold W rowOverhead QueryBits.bound
        gcongr
      rw [List.length_cons,Nat.succ_mul]
      exact h.trans ((Nat.add_le_add hrow ih).trans (by omega))
  have h := aux (List.finRange (m+2))
  rw [List.length_finRange] at h
  exact h.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.add_le_add_right hm 2)) _)

end EllipsoidCut.Grid.Slack
