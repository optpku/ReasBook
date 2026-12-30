/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_SerialMultiply

/-! Row operations using the serialized product. Width three or larger
is only needed for the comparison with the previous budget. -/
namespace FlatnessBits.SerialRows
open Binary ColumnSum SerialProduct
variable {n k : ℕ}

def perTerm (w : ℕ) := time w w + (3*w+2)

theorem exact_time (w : ℕ) : perTerm w = 10*w^2+31*w+17 := by unfold perTerm time ticks;ring

theorem relative (w : ℕ) (hw : 3 ≤ w) : perTerm w ≤ 2*termCost w := by
  rw [exact_time,termCost_eq]
  nlinarith

def row (d y : Fin k → Bits) (base : Bits) : List (Fin k) → Bits × ℕ
  | [] => (base,0)
  | j::js =>
    let a := row d y base js
    let b := SerialProduct.multiply (d j) (y j)
    let c := plus a.1 b.1
    (c.1,a.2+b.2+c.2)

theorem row_word (w : ℕ) (d y : Fin k → ℤ) (base : ℤ) (js : List (Fin k)) :
    row (word w ∘ d) (word w ∘ y) (word w base) js =
      (word w (base + (js.map fun j ↦ d j * y j).sum),js.length*perTerm w) := by
  induction js with
  | nil => simp [row]
  | cons j js ih =>
    rw [row,ih,List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
    simp only [Function.comp_apply,times_word,plus_word]
    rw [show base + (d j * y j + (js.map fun i ↦ d i * y i).sum) =
      base + (js.map fun i ↦ d i * y i).sum + d j * y j by ring, Nat.add_assoc]
    rfl

def rows (D : Fin n → Fin k → Bits) (x : Fin n → Bits) (y : Fin k → Bits) :=
  collect (fun i ↦ some (row (D i) y (x i) (List.finRange k))) (List.finRange n)

def price (n k w : ℕ) := n*(k*perTerm w)

theorem rows_word (w : ℕ) (D : Matrix (Fin n) (Fin k) ℤ) (x : Fin n → ℤ) (y : Fin k → ℤ) :
    rows (fun i ↦ word w ∘ D i) (word w ∘ x) (word w ∘ y) =
      some (List.ofFn (word w ∘ restore D x y),price n k w) := by
  have h (i : Fin n) :
      some (row (word w ∘ D i) (word w ∘ y) ((word w ∘ x) i) (List.finRange k)) =
        some ((word w ∘ restore D x y) i, k * perTerm w) := by
    simp only [Function.comp_apply,row_word,List.length_finRange,← List.ofFn_eq_map,
      List.sum_ofFn,restore,Pi.add_apply,Matrix.mulVec,dotProduct]
  simpa only [List.length_finRange,← List.ofFn_eq_map,rows,price] using
    collect_spec _ (word w ∘ restore D x y) (k * perTerm w) h (List.finRange n)

theorem price_le (n k w : ℕ) (hw : 3 ≤ w) : price n k w ≤ 2*affineCost n k w := by
  unfold price affineCost
  have h := Nat.mul_le_mul_left n (Nat.mul_le_mul_left k (relative w hw))
  convert h using 1
  ring

end FlatnessBits.SerialRows
