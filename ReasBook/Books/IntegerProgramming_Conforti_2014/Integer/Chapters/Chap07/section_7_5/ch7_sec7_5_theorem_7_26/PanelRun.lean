/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap07.section_7_5.ch7_sec7_5_theorem_7_26.ShapeFactor

/-! Execute the panel elimination using the Chapter 7 rational registers.
The inverse notation only occurs in its specification. -/
namespace EllipsoidCut.Grid.ShapePanel
open EncodingSize FixedQuery FlatnessBits FlatnessBits.Forward FlatnessBits.Columns
open scoped Matrix
variable {n : ℕ} {Q : Shape n}

def entry (Q X : Shape n) (r j : Fin n) :=
  Cell.dot (Cell.read ∘ Q r) (Cell.read ∘ X.col j)

lemma entry_eq (Q X : Shape n) (r j : Fin n) :
    (entry Q X r j).val = (Q * X) r j := by
  rw [entry,Cell.dot_val]; rfl

def update (Q X : Shape n) (r i j : Fin n) :=
  let t := ((entry Q X r j).sub (Cell.read ((1 : Shape n) r j))).div (entry Q X r r)
  (Cell.read (X i j)).sub ((Cell.read (X i r)).mul t)

def table (f : Fin n → Fin n → Cell) : Shape n × ℕ :=
  let t := Vector.ofFn fun i => Vector.ofFn (f i)
  (Matrix.of fun i j => ((t.get i).get j).val,
    ∑ i, ∑ j, (put ((t.get i).get j)+8*(n+1)))

lemma update_eq (Q X : Shape n) (r : Fin n) :
    (table (update Q X r)).1 = pivot Q X r := by
  ext i j
  simp [table,update,entry_eq,Cell.read,pivot]

def run (Q : Shape n) : ℕ → Shape n × ℕ
  | 0 => (1,4*(n+1)^2)
  | k+1 =>
    let p := run Q k
    if h : k < n then
      let z := table (update Q p.1 ⟨k,h⟩)
      (z.1,p.2+z.2+2*(n+1))
    else p

lemma run_eq (hq : (realMat Q).PosDef) (k : ℕ) (hk : k ≤ n) :
    (run Q k).1 = (panel Q k)⁻¹ := by
  induction k with
  | zero => simp [run,panel_zero]
  | succ k ih =>
    have h : k < n := hk
    rw [run,dif_pos h]
    dsimp only
    rw [update_eq,ih h.le]
    exact pivot_next _ _ ⟨k,h⟩ (Matrix.mul_nonsing_inv _ (units hq k)) (units hq _)

def rowCell (Q : Shape n) (i j : Fin n) : Cell :=
  let X := run Q i.val
  let a := entry Q X.1 j i
  let c := a.div (Cell.root 2 (entry Q X.1 i i))
  ⟨c.val,X.2+c.work⟩

def build (Q : Shape n) := table (rowCell Q)

lemma build_eq (hq : (realMat Q).PosDef) : (build Q).1 = factorMap Q := by
  ext i j
  have he (r : Fin n) : (Q * (panel Q i.val)⁻¹) r i = (Q * X Q) r i := rfl
  have ht := congrArg (fun A : Shape n => A i j)
    (show (Q * X Q)ᵀ = (X Q)ᵀ * Q by rw [Matrix.transpose_mul,symmetric hq])
  simp only [Matrix.transpose_apply] at ht
  simp only [build,table,Matrix.of_apply,Vector.get_ofFn,rowCell,Cell.div_val,Cell.root_val,
    entry_eq,run_eq hq i.val i.isLt.le,he,factorMap,Matrix.diagonal_mul,energy]
  rw [div_eq_inv_mul,ht]

lemma triangular (hq : (realMat Q).PosDef) : (factorMap Q).BlockTriangular id := by
  intro i j h
  change j < i at h
  have ht : (X Q)ᵀ * Q = (Q * X Q)ᵀ := by rw [Matrix.transpose_mul,symmetric hq]
  rw [factorMap,Matrix.diagonal_mul,ht,Matrix.transpose_apply,lower hq h,mul_zero]

def allowed (A : Shape n) := ∀ i j, if i = j then A i j ≠ 0 else j < i → A i j = 0

instance (A : Shape n) : Decidable (allowed A) := by unfold allowed; infer_instance

lemma allowed_unit {A : Shape n} (h : allowed A) : IsUnit A.det := by
  have ht : A.BlockTriangular id := by
    intro i j hij
    change j < i at hij
    have hh := h i j
    rw [if_neg hij.ne'] at hh
    exact hh hij
  rw [Matrix.det_of_upperTriangular ht]
  exact isUnit_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun i _ => by simpa using h i i)

lemma allowed_build (hq : (realMat Q).PosDef) : allowed (build Q).1 := by
  rw [build_eq hq]
  intro i j
  split
  · subst j
    have hd := (nonsingular hq).ne_zero
    rw [Matrix.det_of_upperTriangular (triangular hq)] at hd
    exact Finset.prod_ne_zero_iff.mp hd i (Finset.mem_univ _)
  · exact triangular hq (i:=i) (j:=j)

end EllipsoidCut.Grid.ShapePanel
