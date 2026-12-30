/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap07.section_7_5.ch7_sec7_5_theorem_7_26.PanelHeight

/-! Uniform growth in each coordinate deletion. No composition of a
one-step running-time polynomial with itself is needed. -/
namespace EllipsoidCut.Grid.ShapePanel
open EncodingSize FixedQuery Eliminate
open scoped Matrix
variable {n t S : ℕ}

def coeff (h : Chart n) : Vec n := fun j => drop h.i h.a j / h.a h.i
def level (h : Chart n) := h.b / h.a h.i
def coeffBits (n S : ℕ) := (n+1)*(2*(S+S+2)+3)
def growth (n S : ℕ) := coeffBits n S+n+1

lemma coeff_height (h : Chart n) (hs : size h ≤ S) :
    Height (coeffBits n S) (coeff h) (level h) := by
  have hh (x : ℚ) (hx : rational x ≤ S) : rational (x/h.a h.i) ≤ 2*(S+S+2)+3 := by
    simpa only [Cell.div_val,Cell.read] using ((Cell.read_safe hx).div (Cell.read_safe ((a_le h h.i).trans hs))).1
  apply row_height
  rw [coeffBits,Nat.succ_mul]
  exact Nat.add_le_add (vec_le (fun j => hh _ ((a_le h (h.i.succAbove j)).trans hs)))
    (hh _ ((b_le h).trans hs))

lemma extend_height (h : Chart n) {q : Vec n} (hs : size h ≤ S) (hq : Height t q 0) :
    Height (t+growth n S) (extend h q).1 0 := by
  obtain ⟨d,hd,hd',hq,_⟩ := hq
  obtain ⟨e,he,he',ha,hb⟩ := coeff_height h hs
  have hi : t+coeffBits n S+n+1 = t+growth n S := by unfold growth; omega
  have hl : t+coeffBits n S ≤ t+growth n S := by omega
  refine ⟨d*e,Nat.mul_pos hd he,(Nat.mul_le_mul hd' he').trans ?_,?_,zero_small _ _⟩
  · rw [← pow_add]; exact Nat.pow_le_pow_right (by decide) hl
  intro j
  cases j using Fin.succAboveCases h.i with
  | p i =>
    simpa [extend] using ((hq i).mul (one_small (coeffBits n S) e)).mono hl
  | x =>
    have hy := sum_small (q:=fun j => q j*coeff h j) (fun j => (hq j).mul (ha j))
    have hu := (((one_small t d).mul hb).mono (Nat.le_add_right _ n)).sub hy
    rw [hi,one_mul] at hu
    have hz : (solveCell h q).val = level h - ∑ j, q j*coeff h j := by
      simp only [solveCell,Cell.div_val,Cell.sub_val,Cell.dot_val,Function.comp_apply,
        Cell.read,level,coeff,dotProduct,sub_div,Finset.sum_div]
      congr 1
      apply Finset.sum_congr rfl
      intros
      ring
    simpa [extend,hz] using hu

lemma row_height_step (h : Chart n) {g : Vec (n+1)} {b : ℚ}
    (hs : size h ≤ S) (hg : Height t g b) :
    Height (t+growth n S) (changeRow h g b).1.1 (changeRow h g b).1.2 := by
  obtain ⟨d,hd,hd',hg,hv⟩ := hg
  obtain ⟨e,he,he',ha,hb⟩ := coeff_height h hs
  have hl : t+coeffBits n S+1 ≤ t+growth n S := by unfold growth; omega
  have hu {x y : ℚ} (hx : Small t d x) (hy : Small (coeffBits n S) e (y/h.a h.i)) :
      Small (t+growth n S) (d*e) (Eliminate.adjust h g x y).val := by
    have hh := ((hx.mul (one_small (coeffBits n S) e)).sub ((hg h.i).mul hy)).mono hl
    have hz : (Eliminate.adjust h g x y).val = x*1-g h.i*(y/h.a h.i) := by
      simp [Eliminate.adjust,Cell.read]; ring
    rwa [hz]
  refine ⟨d*e,Nat.mul_pos hd he,(Nat.mul_le_mul hd' he').trans ?_,?_,hu hv hb⟩
  · rw [← pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)
  intro i
  simp only [changeRow,Vector.get_ofFn]
  exact hu (hg (h.i.succAbove i)) (ha i)

end EllipsoidCut.Grid.ShapePanel
