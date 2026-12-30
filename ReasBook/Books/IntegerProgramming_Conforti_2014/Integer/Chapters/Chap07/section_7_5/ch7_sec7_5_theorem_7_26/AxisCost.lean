/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap07.section_7_5.ch7_sec7_5_theorem_7_26.AxisSearch

/-! Dyadic endpoint invariant and bit bounds on *all* branches, even
when every query is rejected and the polyhedron is empty. -/
namespace EllipsoidCut.Grid.Axis
open EncodingSize FixedQuery
open scoped Matrix

def register (D T : ℕ) := D+1+2*(T+1)+1

structure Stored (D t : ℕ) (x : ℚ) : Prop where
  range : -radius D ≤ x ∧ x ≤ radius D
  integral : ∃ z : ℤ, (2:ℚ)^t*x = z

lemma Stored.length {D t T : ℕ} {x : ℚ} (h : Stored D t x) (ht : t ≤ T) :
    rational x ≤ register D T := by
  refine fraction_width (D:=2^t) (K:=D+1) (L:=T+1) (by positivity)
    (pow_lt_pow_right₀ (by decide) (by omega)) ?_ ?_
  · push_cast; exact h.integral
  · have ha : |x| ≤ (2:ℚ)^(D+1) := abs_le.mpr h.range
    exact_mod_cast ha

lemma Stored.next {D t : ℕ} {x : ℚ} (h : Stored D t x) : Stored D (t+1) x := by
  obtain ⟨z,e⟩ := h.integral
  refine ⟨h.range,2*z,?_⟩
  rw [pow_succ',mul_assoc,e]
  push_cast; rfl

lemma midpoint {D t : ℕ} {x y : ℚ} (h : Stored D t x) (k : Stored D t y) :
    Stored D (t+1) (middle x y).val := by
  obtain ⟨z,hz⟩ := h.integral
  obtain ⟨w,hw⟩ := k.integral
  rw [mid_val]
  refine ⟨⟨by linarith [h.range.1,k.range.1],by linarith [h.range.2,k.range.2]⟩,z+w,?_⟩
  rw [pow_succ,Int.cast_add,← hz,← hw]
  ring

lemma endpoints (D : ℕ) : Stored D 0 (-radius D) ∧ Stored D 0 (radius D) := by
  have hn : -radius D ≤ radius D := neg_le_self (by unfold radius; positivity)
  exact ⟨⟨⟨le_rfl,hn⟩,-(2^(D+1)),by simp [radius]⟩,
    ⟨⟨hn,le_rfl⟩,2^(D+1),by simp [radius]⟩⟩

def pointBits (s : ℕ) := 2*(3+s)+3

lemma point_size {d y : ℚ} {W : ℕ} (hd : d=1 ∨ d= -1) (hw : rational y ≤ W) :
    rationalVector (point d y) ≤ pointBits W ∧
    put ((Cell.read d).mul (Cell.read y)) ≤ Cell.cap (pointBits W)+pointBits W := by
  have h := (Cell.read_safe (small_dir hd)).mul (Cell.read_safe hw)
  exact ⟨by simpa [point,pointBits,rationalVector_eq_sum,Cell.read] using h.1,Frame.put_le h⟩

def testCost (W U : ℕ) :=
  let z := 2*(U+3)+3
  Cell.cap (pointBits W)+pointBits W+U+2+Cell.cap z+QueryBits.bound (rational 0+z)

lemma test_cost {d y : ℚ} {W U : ℕ} (p : Plan 1) (hd : d=1 ∨ d= -1)
    (hw : rational y ≤ W) (hu : ∀ q, rationalVector q ≤ pointBits W → (p.run q).2 ≤ U) :
    (test p d y).2 ≤ testCost W U := by
  obtain ⟨hy,hc⟩ := point_size hd hw
  have h := hu _ hy
  unfold test
  dsimp only
  cases e : (p.run (point d y)).1.1 with
  | cut a b =>
    have hm := (Cell.read_safe (((coord_bits a 0).trans (cut_length p _ e)).trans h)).mul
      (Cell.read_safe (small_dir hd))
    exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add hc h) _) hm.2)
      ((QueryBits.lt_cost_le _ _).trans (QueryBits.bound_mono (Nat.add_le_add_left hm.1 _)))
  | _ => unfold testCost; dsimp only; omega

def midBits (W : ℕ) := 2*((4*(W+W)+15)+rational 2+2)+3

def stepCost (W T U : ℕ) := T+2+(Cell.cap (midBits W)+midBits W)+testCost W U

lemma search_cost (p : Plan 1) {d : ℚ} (hd : d=1 ∨ d= -1) {D T U : ℕ}
    (hu : ∀ q, rationalVector q ≤ pointBits (register D T) → (p.run q).2 ≤ U)
    (k t : ℕ) (ht : t+k ≤ T) {l r : ℚ} (hl : Stored D t l) (hr : Stored D t r) :
    let W := register D T
    rational (search p d k l r).1 ≤ W ∧ (search p d k l r).2 ≤ 1+W+k*stepCost W T U := by
  induction k generalizing l r t with
  | zero =>
    simp only [search,Nat.zero_mul,add_zero]
    exact ⟨hl.length (by omega),Nat.add_le_add_left (hl.length (by omega)) _⟩
  | succ k ih =>
    let W := register D T
    have hle : t ≤ T := by omega
    have hm := midpoint hl hr
    have hw : Cell.Safe (middle l r) (midBits W) :=
      ((Cell.read_safe (hl.length hle)).add (Cell.read_safe (hr.length hle))).div
        (Cell.read_safe le_rfl)
    have hc := test_cost p hd (hm.length (T:=T) (by omega)) hu
    have hh : k+2+put (middle l r)+(test p d (middle l r).val).2 ≤ stepCost W T U :=
      Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_right (by omega : k ≤ T) _)
        (Frame.put_le hw)) hc
    unfold W at hh
    have hk : t+1+k ≤ T := by omega
    simp only [search,Nat.succ_mul k]
    split
    · obtain ⟨h1,h2⟩ := ih _ hk hl.next hm
      exact ⟨h1,by omega⟩
    · obtain ⟨h1,h2⟩ := ih _ hk hm hr.next
      exact ⟨h1,by omega⟩

def resultBits (D : ℕ) := restoreWidth (stopWidth 3 (register D (steps D)) D) D
def locateCost (D U : ℕ) :=
  let T := steps D
  let W := register D T
  1+W+T*stepCost W T U+postCost 3 W D

lemma locate_spec (p : Plan 1) {d : ℚ} (hd : d=1 ∨ d= -1) (D : ℕ) {U : ℕ}
    (hu : ∀ q, rationalVector q ≤ pointBits (register D (steps D)) → (p.run q).2 ≤ U) :
    let l := (search p d (steps D) (-radius D) (radius D)).1
    (locate p d D).1 = recover D l (l+margin D) ∧ SizeQ (resultBits D) (locate p d D).1 ∧
    (locate p d D).2 ≤ locateCost D U := by
  obtain ⟨h1,h2⟩ := search_cost p hd hu (steps D) 0 (by omega) (endpoints D).1 (endpoints D).2
  have hv (x : ℚ) : rationalVector (n:=1) (fun _ => x) = rational x := by
    simp [rationalVector_eq_sum]
  obtain ⟨he,hw,hc⟩ := post_spec (n:=1) D (c:=fun _ => 1) (C:=3)
    (by rw [hv]; decide) (y:=fun _ => (search p d (steps D) (-radius D) (radius D)).1)
    (Q:=register D (steps D)) (by rw [hv]; exact h1)
  simp only [dotProduct,Fin.sum_univ_one,one_mul] at he
  exact ⟨he,hw,Nat.add_le_add h2 hc⟩

end EllipsoidCut.Grid.Axis
