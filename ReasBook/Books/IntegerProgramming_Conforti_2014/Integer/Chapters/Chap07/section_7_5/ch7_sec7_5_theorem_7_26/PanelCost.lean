/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap07.section_7_5.ch7_sec7_5_theorem_7_26.PanelRun

/-! Uniform entry and execution bounds for the EncodingSize.rational factor.
Bounding each intermediate inverse directly avoids iterating the
one-step arithmetic bound as a function of the dimension. -/
namespace EllipsoidCut.Grid.ShapePanel
open EncodingSize FixedQuery FlatnessBits FlatnessBits.Forward FlatnessBits.Columns

open scoped Matrix
variable {n s : ℕ} {Q : Shape n}

def invBits (n s : ℕ) := entryCap (Forward.Elim.pad (n*(n*s)+n*2))
def dotBits (n s : ℕ) := 2*(n*s+n*invBits n s)+3
def pivotBits (n s : ℕ) :=
  let t := dotBits n s
  let v := 2*((4*(t+3+2)+15)+t+2)+3
  let w := invBits n s
  4*(w+(2*(w+v)+3)+2)+15
def tabCost (n s : ℕ) := n*(n*(Cell.cap s+s+8*(n+1)))
def loopCost (n s k : ℕ) := 4*(n+1)^2+k*(tabCost n (pivotBits n s)+2*(n+1))
def rowBits (n s : ℕ) := 2*(dotBits n s+100*(dotBits n s+4+1)+2)+3
def buildCost (n s : ℕ) :=
  let w := rowBits n s
  n*(n*(loopCost n s n+Cell.cap w+w+8*(n+1)))

lemma inv_le (hq : (realMat Q).PosDef) (hw : ∀ i j, EncodingSize.rational (Q i j) ≤ s)
    (k : ℕ) (hk : k ≤ n) (i j : Fin n) :
    EncodingSize.rational ((run Q k).1 i j) ≤ invBits n s := by
  rw [run_eq hq k hk]
  have hs : rational_linear_system_encoding_size Q 0 ≤ n*(n*s)+n*2 :=
    Nat.add_le_add (Precision.matrix_bound _ hw)
      (vec_le fun _ => show EncodingSize.rational 0 ≤ 2 by decide)
  exact entry_bound _ _ (units hq k) (Forward.Elim.panel_bits Q 0 hs k) i j

lemma entry_safe (hq : (realMat Q).PosDef) (hw : ∀ i j, EncodingSize.rational (Q i j) ≤ s)
    (k : ℕ) (hk : k ≤ n) (i j : Fin n) :
    Cell.Safe (entry Q (run Q k).1 i j) (dotBits n s) :=
  Cell.dot_safe (fun l => Cell.read_safe (hw i l)) (fun l => Cell.read_safe (inv_le hq hw k hk l j))

lemma update_safe (hq : (realMat Q).PosDef) (hw : ∀ i j, EncodingSize.rational (Q i j) ≤ s)
    (r i j : Fin n) :
    Cell.Safe (update Q (run Q r.val).1 r i j) (pivotBits n s) := by
  have h := entry_safe hq hw r.val r.isLt.le r
  have inv := inv_le hq hw r.val r.isLt.le i
  have ht : EncodingSize.rational ((1 : Shape n) r j) ≤ 3 := by rw [Matrix.one_apply]; split <;> decide
  exact (Cell.read_safe (inv j)).sub ((Cell.read_safe (inv r)).mul
    (((h j).sub (Cell.read_safe ht)).div (h r)))

lemma table_le {f : Fin n → Fin n → Cell} {W : ℕ} (h : ∀ i j, put (f i j) ≤ W) :
    (table f).2 ≤ n*(n*(W+8*(n+1))) := by
  simp only [table,Vector.get_ofFn]
  have ha := Finset.sum_le_sum (s:=Finset.univ) fun i _ => Finset.sum_le_sum (s:=Finset.univ)
    fun j _ => Nat.add_le_add_right (h i j) (8*(n+1))
  simpa using ha

lemma run_le (hq : (realMat Q).PosDef) (hw : ∀ i j, EncodingSize.rational (Q i j) ≤ s)
    (k : ℕ) (hk : k ≤ n) : (run Q k).2 ≤ loopCost n s k := by
  induction k with
  | zero => simp [run,loopCost]
  | succ k ih =>
    let r : Fin n := ⟨k,hk⟩
    have ht := table_le (fun i j => Frame.put_le (update_safe hq hw r i j))
    rw [run,dif_pos (show k < n from hk)]
    change _ + _ + _ ≤ _
    rw [loopCost,Nat.succ_mul k,← add_assoc (4*(n+1)^2),← add_assoc (4*(n+1)^2+_)]
    exact Nat.add_le_add_right (Nat.add_le_add (ih (Nat.le_of_succ_le hk)) ht) _

lemma emitted (hq : (realMat Q).PosDef) (hw : ∀ i j, EncodingSize.rational (Q i j) ≤ s)
    (i j : Fin n) :
    EncodingSize.rational (rowCell Q i j).val ≤ rowBits n s ∧
    put (rowCell Q i j) ≤ loopCost n s n+Cell.cap (rowBits n s)+rowBits n s := by
  have h := entry_safe hq hw i.val i.isLt.le
  have hz := (h j i).div ((h i i).root (p:=2) (t:=4) (by decide))
  have hi : loopCost n s i.val ≤ loopCost n s n :=
    Nat.add_le_add_left (Nat.mul_le_mul_right _ i.isLt.le) _
  exact ⟨hz.1,Nat.add_le_add (Nat.add_le_add ((run_le hq hw _ i.isLt.le).trans hi) hz.2) hz.1⟩

lemma build_le (hq : (realMat Q).PosDef) (hw : ∀ i j, EncodingSize.rational (Q i j) ≤ s) :
    rational_matrix_encoding_size (build Q).1 ≤ n*(n*rowBits n s) ∧
    (build Q).2 ≤ buildCost n s := by
  refine ⟨Precision.matrix_bound _ (fun i j => ?_),table_le (fun i j => (emitted hq hw i j).2)⟩
  simp only [build,table,Matrix.of_apply,Vector.get_ofFn]
  exact (emitted hq hw i j).1

end EllipsoidCut.Grid.ShapePanel
