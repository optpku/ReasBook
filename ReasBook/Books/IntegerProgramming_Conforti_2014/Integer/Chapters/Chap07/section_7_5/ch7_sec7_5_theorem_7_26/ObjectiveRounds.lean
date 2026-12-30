/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap07.section_7_5.ch7_sec7_5_theorem_7_26.ObjectiveValue

/-! Binary interval registers, the exact arithmetic debits of their
updates, the actual feasibility replies, and rational recovery. -/
namespace EllipsoidCut.Grid.Objective
open EncodingSize FixedQuery Axis
open scoped Matrix
variable {n D T U : ℕ} {p : Test n}

def roundBill (W T U : ℕ) := T+2+(Cell.cap (midBits W)+midBits W)+U

lemma rounds (hu : ∀ t, rational t ≤ Axis.register D T → (p t).2 ≤ U)
    (k t : ℕ) (ht : t+k ≤ T) {l r : ℚ} (hl : Stored D t l) (hr : Stored D t r) :
    let W := Axis.register D T
    rational (search p k l r).1 ≤ W ∧ (search p k l r).2 ≤ 1+W+k*roundBill W T U := by
  induction k generalizing l r t with
  | zero =>
    simp only [search,Nat.zero_mul,add_zero]
    exact ⟨hl.length (by omega),Nat.add_le_add_left (hl.length (by omega)) _⟩
  | succ k ih =>
    let W := Axis.register D T
    have hle : t ≤ T := by omega
    have hm := midpoint hl hr
    have hw : Cell.Safe (middle l r) (midBits W) :=
      ((Cell.read_safe (hl.length hle)).add (Cell.read_safe (hr.length hle))).div
        (Cell.read_safe le_rfl)
    have hc := hu _ (hm.length (by omega))
    have hh : k+2+put (middle l r)+(p (middle l r).val).2 ≤ roundBill W T U :=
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

def value (p : Test n) (D : ℕ) :=
  let r := search p (steps D) (-radius D) (radius D)
  let v := post D (n:=1) (fun _ => 1) (fun _ => r.1)
  (v.1,r.2+v.2)

def widthAt (D : ℕ) := Axis.register D (steps D)
def valueBill (D U : ℕ) :=
  let W := widthAt D
  1+W+steps D*roundBill W (steps D) U+postCost 3 W D

lemma value_spec (p : Test n) (D : ℕ)
    (hu : ∀ t, rational t ≤ widthAt D → (p t).2 ≤ U) :
    let l := (search p (steps D) (-radius D) (radius D)).1
    (value p D).1 = recover D l (l+margin D) ∧ SizeQ (resultBits D) (value p D).1 ∧
    (value p D).2 ≤ valueBill D U := by
  obtain ⟨h1,h2⟩ := rounds hu (steps D) 0 (by omega) (Axis.endpoints D).1 (Axis.endpoints D).2
  have hv (x : ℚ) : rationalVector (n:=1) (fun _ => x) = rational x := by
    simp [rationalVector_eq_sum]
  obtain ⟨he,hw,hc⟩ := post_spec (n:=1) D (c:=fun _ => 1) (C:=3)
    (by rw [hv]; decide) (y:=fun _ => (search p (steps D) (-radius D) (radius D)).1)
    (Q:=widthAt D) (by rw [hv]; exact h1)
  simp only [dotProduct,Fin.sum_univ_one,one_mul] at he
  exact ⟨he,hw,Nat.add_le_add h2 hc⟩

lemma value_rate {ι : Type*} {L d : ι → ℕ} (h : Rate L d) (σ : Polynomial ℕ) :
    Rate L (fun i => valueBill (d i) (σ.eval (L i+widthAt (d i)))) ∧
    Rate L (fun i => resultBits (d i)) := by
  have l : Rate L L := Rate.small fun _ => le_rfl
  have a := Rate.const L 1
  have b := Rate.const L 2
  have t := (h.add b).add ((b.mul h).add a)
  have w := ((h.add a).add (b.mul (t.add a))).add a
  have mid := (b.mul (((((Rate.const L 4).mul (w.add w)).add (Rate.const L 15)).add
    (Rate.const L (rational 2))).add b)).add (Rate.const L 3)
  have r := ((t.add b).add (mid.cap.add mid)).add ((l.add w).eval σ)
  obtain ⟨hp,hq⟩ := (Rate.const L 3).post w h
  exact ⟨((a.add w).add (t.mul r)).add hp,hq⟩

end EllipsoidCut.Grid.Objective
