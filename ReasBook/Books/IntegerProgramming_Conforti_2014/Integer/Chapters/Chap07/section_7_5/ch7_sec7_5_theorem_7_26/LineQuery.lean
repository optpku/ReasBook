/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap07.section_7_5.ch7_sec7_5_theorem_7_26.EquationStep

/-! Axis bisection over the compiled separator. Keep the original midpoint,
endpoint, postprocessing and cost bounds. Only ask for the action and its cost. -/
namespace EllipsoidCut.Grid.LineQuery
open EncodingSize FixedQuery Axis Opaque
open scoped Matrix

structure Verified (P : Set (V 1)) where
  program : Source 1
  execution : ∀ q, Separates P q (program.ask q).1

def test (p : Source 1) (d y : ℚ) : Bool × ℕ :=
  let r := p.ask (Axis.point d y)
  let w := put ((Cell.read d).mul (Cell.read y))+r.2+2
  match r.1 with
  | .cut a _ =>
    let z := (Cell.read (a 0)).mul (Cell.read d)
    let t := QueryBits.lt 0 z.val
    (t.1,w+z.work+t.2)
  | _ => (false,w)

lemma test_spec {P : Set (V 1)} {x d : ℚ} {D : ℕ} (h : Target P d D x)
    (s : Verified P) (y : ℚ) (hy : y ≤ radius D) :
    if (test s.program d y).1 then x ≤ y else y ≤ x := by
  have hs := s.execution (Axis.point d y)
  cases e : (s.program.ask (Axis.point d y)).1 <;> rw [e] at hs <;> simp only [test,e]
  case inside => exact h.upper _ hs hy
  case cut a b =>
    have he := (hs.1 _ h.mem).trans_lt hs.2
    simp only [dotProduct,Fin.sum_univ_one,realVec,Axis.point,← Rat.cast_mul] at he
    have hh : a 0*d*x < a 0*d*y := by simpa only [mul_assoc] using (show a 0*(d*x) < a 0*(d*y) by exact_mod_cast he)
    simp only [QueryBits.lt_iff,Cell.mul_val,Cell.read]
    split
    · rename_i ht
      exact ((mul_lt_mul_iff_right₀ ht).mp hh).le
    · rename_i ht
      exact le_of_not_gt fun hl => hh.not_ge (mul_le_mul_of_nonpos_left hl.le (le_of_not_gt ht))
  all_goals contradiction

def search (p : Source 1) (d : ℚ) : ℕ → ℚ → ℚ → ℚ × ℕ
  | 0,l,_ => (l,1+rational l)
  | k+1,l,r =>
    let m := middle l r
    let a := test p d m.val
    let z := if a.1 then search p d k l m.val else search p d k m.val r
    (z.1,k+2+put m+a.2+z.2)

lemma search_spec {P : Set (V 1)} {x d : ℚ} {D : ℕ} (h : Target P d D x)
    (s : Verified P) (k : ℕ) (l r : ℚ)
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

def locate (p : Source 1) (d : ℚ) (D : ℕ) :=
  let r := search p d (steps D) (-radius D) (radius D)
  let v := post D (n:=1) (fun _ => 1) (fun _ => r.1)
  (v.1,r.2+v.2)

lemma near {P : Set (V 1)} {x d : ℚ} {D : ℕ} (h : Target P d D x)
    (s : Verified P) :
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

lemma test_cost {d y : ℚ} {W U : ℕ} (p : Source 1) (hd : d=1 ∨ d= -1)
    (hw : rational y ≤ W) (hu : ∀ q, rationalVector q ≤ pointBits W → (p.ask q).2 ≤ U) :
    (test p d y).2 ≤ Axis.testCost W U := by
  obtain ⟨hy,hc⟩ := point_size hd hw
  have h := hu _ hy
  unfold test
  dsimp only
  cases e : (p.ask (Axis.point d y)).1 with
  | cut a b =>
    have hm := (Cell.read_safe (((coord_bits a 0).trans ((Nat.le_add_right _ _).trans (p.writes _ e))).trans h)).mul
      (Cell.read_safe (small_dir hd))
    exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add hc h) _) hm.2)
      ((QueryBits.lt_cost_le _ _).trans (QueryBits.bound_mono (Nat.add_le_add_left hm.1 _)))
  | _ => unfold Axis.testCost; dsimp only; omega

lemma search_cost (p : Source 1) {d : ℚ} (hd : d=1 ∨ d= -1) {D T U : ℕ}
    (hu : ∀ q, rationalVector q ≤ pointBits (Axis.register D T) → (p.ask q).2 ≤ U)
    (k t : ℕ) (ht : t+k ≤ T) {l r : ℚ} (hl : Stored D t l) (hr : Stored D t r) :
    let W := Axis.register D T
    rational (search p d k l r).1 ≤ W ∧ (search p d k l r).2 ≤ 1+W+k*Axis.stepCost W T U := by
  induction k generalizing l r t with
  | zero =>
    simp only [search,Nat.zero_mul,add_zero]
    exact ⟨hl.length (by omega),Nat.add_le_add_left (hl.length (by omega)) _⟩
  | succ k ih =>
    let W := Axis.register D T
    have hle : t ≤ T := by omega
    have hm := midpoint hl hr
    have hw : Cell.Safe (middle l r) (Axis.midBits W) :=
      ((Cell.read_safe (hl.length hle)).add (Cell.read_safe (hr.length hle))).div
        (Cell.read_safe le_rfl)
    have hc := test_cost p hd (hm.length (T:=T) (by omega)) hu
    have hh : k+2+put (middle l r)+(test p d (middle l r).val).2 ≤ Axis.stepCost W T U :=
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

lemma locate_spec (p : Source 1) {d : ℚ} (hd : d=1 ∨ d= -1) (D : ℕ) {U : ℕ}
    (hu : ∀ q, rationalVector q ≤ pointBits (Axis.register D (steps D)) → (p.ask q).2 ≤ U) :
    let l := (search p d (steps D) (-radius D) (radius D)).1
    (locate p d D).1 = recover D l (l+margin D) ∧ SizeQ (resultBits D) (locate p d D).1 ∧
    (locate p d D).2 ≤ locateCost D U := by
  obtain ⟨h1,h2⟩ := search_cost p hd hu (steps D) 0 (by omega) (Axis.endpoints D).1 (Axis.endpoints D).2
  have hv (x : ℚ) : rationalVector (n:=1) (fun _ => x) = rational x := by
    simp [rationalVector_eq_sum]
  obtain ⟨he,hw,hc⟩ := post_spec (n:=1) D (c:=fun _ => 1) (C:=3)
    (by rw [hv]; decide) (y:=fun _ => (search p d (steps D) (-radius D) (radius D)).1)
    (Q:=Axis.register D (steps D)) (by rw [hv]; exact h1)
  simp only [dotProduct,Fin.sum_univ_one,one_mul] at he
  exact ⟨he,hw,Nat.add_le_add h2 hc⟩

end EllipsoidCut.Grid.LineQuery
