/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap07.section_7_5.ch7_sec7_5_theorem_7_26.AxisTarget

/-! One-dimensional bisection. Every strict separating cut points away
from the desired endpoint, including when the feasible set is a singleton. -/
namespace EllipsoidCut.Grid.Axis
open EncodingSize FixedQuery
open scoped Matrix


def test (p : Plan 1) (d y : ℚ) : Bool × ℕ :=
  let r := p.run (point d y)
  let w := put ((Cell.read d).mul (Cell.read y))+r.2+2
  match r.1.1 with
  | .cut a _ =>
    let z := (Cell.read (a 0)).mul (Cell.read d)
    let t := QueryBits.lt 0 z.val
    (t.1,w+z.work+t.2)
  | _ => (false,w)

lemma test_spec {P : Set (V 1)} {x d : ℚ} {D : ℕ} (h : Target P d D x)
    (s : LinearSeparationSolver P) (y : ℚ) (hy : y ≤ radius D) :
    if (test s.program d y).1 then x ≤ y else y ≤ x := by
  have hs := (s.execution (point d y)).1
  cases e : (s.program.run (point d y)).1.1 <;> rw [e] at hs <;> simp only [test,e]
  case inside => exact h.upper _ hs hy
  case cut a b =>
    have he := (hs.1 _ h.mem).trans_lt hs.2
    simp only [dotProduct,Fin.sum_univ_one,realVec,point,← Rat.cast_mul] at he
    have hh : a 0*d*x < a 0*d*y := by simpa only [mul_assoc] using (show a 0*(d*x) < a 0*(d*y) by exact_mod_cast he)
    simp only [QueryBits.lt_iff,Cell.mul_val,Cell.read]
    split
    · rename_i ht
      exact ((mul_lt_mul_iff_right₀ ht).mp hh).le
    · rename_i ht
      exact le_of_not_gt fun hl => hh.not_ge (mul_le_mul_of_nonpos_left hl.le (le_of_not_gt ht))
  all_goals contradiction

def middle (l r : ℚ) := ((Cell.read l).add (Cell.read r)).div (Cell.read 2)

@[simp] lemma mid_val (l r : ℚ) : (middle l r).val = (l+r)/2 := by simp [middle,Cell.read]

def search (p : Plan 1) (d : ℚ) : ℕ → ℚ → ℚ → ℚ × ℕ
  | 0,l,_ => (l,1+rational l)
  | k+1,l,r =>
    let m := middle l r
    let a := test p d m.val
    let z := if a.1 then search p d k l m.val else search p d k m.val r
    (z.1,k+2+put m+a.2+z.2)

lemma search_spec {P : Set (V 1)} {x d : ℚ} {D : ℕ} (h : Target P d D x)
    (s : LinearSeparationSolver P) (k : ℕ) (l r : ℚ)
    (hl : l ≤ x) (hr : x ≤ r) (hb : r ≤ radius D) :
    let z := (search s.program d k l r).1
    z ≤ x ∧ (x-z)*2^k ≤ r-l := by
  induction k generalizing l r with
  | zero =>
    simp only [search,pow_zero,mul_one]
    exact ⟨hl,sub_le_sub hr le_rfl⟩
  | succ k ih =>
    rw [search]
    simp only [mid_val,pow_succ]
    have ht := test_spec h s ((l+r)/2) (by linarith)
    split at ht <;> rename_i e
    · rw [if_pos e]
      have hu := ih l _ hl ht (by linarith)
      exact ⟨hu.1,by linarith only [hu.2]⟩
    · rw [if_neg e]
      have hu := ih _ r ht hr hb
      exact ⟨hu.1,by linarith only [hu.2]⟩

def steps (D : ℕ) := D+2+(2*D+1)
def locate (p : Plan 1) (d : ℚ) (D : ℕ) :=
  let r := search p d (steps D) (-radius D) (radius D)
  let v := post D (n:=1) (fun _ => 1) (fun _ => r.1)
  (v.1,r.2+v.2)

lemma near {P : Set (V 1)} {x d : ℚ} {D : ℕ} (h : Target P d D x)
    (s : LinearSeparationSolver P) :
    let l := (search s.program d (steps D) (-radius D) (radius D)).1
    recover D l (l+margin D) = some x := by
  have he := search_spec h s (steps D) _ _ h.range.1 h.range.2 le_rfl
  let l := (search s.program d (steps D) (-radius D) (radius D)).1
  have e : (x-l)*2^steps D ≤ radius D - -radius D := he.2
  refine recover_spec h.den he.1 ?_ ?_
  · change x ≤ l + _
    rw [← sub_le_iff_le_add',margin,le_div_iff₀ (by positivity)]
    have hp : (2:ℚ)^steps D = (2*((2:ℚ)^D)^2)*(2*radius D) := by
      unfold steps radius
      rw [pow_add,pow_succ _ (2*D),Nat.mul_comm 2 D,pow_mul,pow_add]
      ring
    rw [hp,← mul_assoc] at e
    apply le_of_mul_le_mul_right _ (show 0 < 2*radius D by unfold radius; positivity)
    linarith only [e]
  · rw [add_sub_cancel_left,margin]
    field_simp
    norm_num

end EllipsoidCut.Grid.Axis
