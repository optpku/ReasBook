/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap07.section_7_5.ch7_sec7_5_theorem_7_26.ObjectiveFamily

/-! An optimum of the bounded member is a short rational. Test the
thresholds by feasibility and recover that exact number. -/
namespace EllipsoidCut.Grid.Objective
open EncodingSize FixedQuery Axis
open scoped Matrix
variable {n D H : ℕ} {P : Set (V n)} {c : Vec n} {x : ℚ}

structure Maximum (P : Set (V n)) (c : Vec n) (D : ℕ) (x : ℚ) : Prop where
  hit : (above P c x).Nonempty
  upper : ∀ z ∈ P, realVec c ⬝ᵥ z ≤ (x:ℝ)
  range : -radius D ≤ x ∧ x ≤ radius D
  den : x.den ≤ 2^D

def digits (C H : ℕ) := 2*(C+H)+3

lemma maximum (hh : Reduce.Hull P H) (hp : P.Nonempty) (c : Vec n) :
    ∃ x, Maximum P c (digits (rationalVector c) H) x := by
  obtain ⟨k,v,he,hv⟩ := hh
  have ne : (Finset.univ : Finset (Fin k)).Nonempty := by
    by_contra hn
    have hem : Set.range (fun i => realVec (v i)) = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      rintro _ ⟨i,_⟩
      exact hn ⟨i,Finset.mem_univ _⟩
    rw [he,hem,convexHull_empty] at hp
    exact Set.not_nonempty_empty hp
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ (fun j => c ⬝ᵥ v j) ne
  let x := c ⬝ᵥ v i
  let d := digits (rationalVector c) H
  have hx : rational x ≤ d := (dot_bits c (v i)).trans
    (Nat.add_le_add_right (Nat.mul_le_mul_left 2 (Nat.add_le_add_left (hv i) _)) _)
  refine ⟨x,⟨realVec (v i),?_,(cast_dot c (v i)).le⟩,?_,?_,?_⟩
  · rw [he]; exact subset_convexHull ℝ _ ⟨i,rfl⟩
  · intro z hz
    rw [he] at hz
    change z ∈ {y : V n | realVec c ⬝ᵥ y ≤ (x:ℝ)}
    refine convexHull_min ?_ ?_ hz
    · rintro _ ⟨j,rfl⟩
      change realVec c ⬝ᵥ realVec (v j) ≤ (x:ℝ)
      rw [← cast_dot]
      exact_mod_cast hi j (Finset.mem_univ _)
    intro y hy z hz a b ha hb hab
    simp only [Set.mem_setOf_eq,dotProduct_add,dotProduct_smul,smul_eq_mul] at *
    exact (add_le_add (mul_le_mul_of_nonneg_left hy ha) (mul_le_mul_of_nonneg_left hz hb)).trans_eq
      (by rw [← add_mul,hab,one_mul])
  · have hu : |x| ≤ (2:ℚ)^d := by exact_mod_cast abs_le_pow hx
    exact abs_le.mp (hu.trans (pow_le_pow_right₀ (by norm_num) (Nat.le_succ d)))
  · rw [rational_eq] at hx
    exact (Nat.size_le.mp (show x.den.size ≤ d by omega)).le

def rejected : ShapePanel.Answer n → Bool
  | .no => true
  | _ => false

def Valid (P : Set (V n)) (c : Vec n) (p : Test n) :=
  ∀ t, ShapePanel.Decides (above P c t) (p t).1

lemma split_at {p : Test n} (ho : Valid P c p) (hm : Maximum P c D x) (t : ℚ) :
    if rejected (p t).1 then x ≤ t else t ≤ x := by
  have h := ho t
  cases e : (p t).1 <;> rw [e] at h
  case yes y =>
    exact (show t ≤ x by exact_mod_cast h.2.trans (hm.upper _ h.1))
  case no =>
    apply le_of_not_gt
    intro ht
    obtain ⟨y,hy,hv⟩ := hm.hit
    exact Set.not_nonempty_iff_eq_empty.mpr h
      ⟨y,hy,(show (t:ℝ) ≤ x by exact_mod_cast ht.le).trans hv⟩
  case stuck => exact False.elim h

def search (p : Test n) : ℕ → ℚ → ℚ → ℚ × ℕ
  | 0,l,_ => (l,1+rational l)
  | k+1,l,r =>
    let m := middle l r
    let a := p m.val
    let z := if rejected a.1 then search p k l m.val else search p k m.val r
    (z.1,k+2+put m+a.2+z.2)

lemma bracket {p : Test n} (ho : Valid P c p) (hm : Maximum P c D x)
    (k : ℕ) (l r : ℚ) (hl : l ≤ x) (hr : x ≤ r) :
    let z := (search p k l r).1
    z ≤ x ∧ (x-z)*2^k ≤ r-l := by
  induction k generalizing l r with
  | zero =>
    simp only [search,pow_zero,mul_one]
    exact ⟨hl,sub_le_sub hr le_rfl⟩
  | succ k ih =>
    rw [search]
    simp only [mid_val,pow_succ]
    have ht := split_at ho hm ((l+r)/2)
    split at ht <;> rename_i e
    · rw [if_pos e]
      have hu := ih l _ hl ht
      exact ⟨hu.1,by linarith only [hu.2]⟩
    · rw [if_neg e]
      have hu := ih _ r ht hr
      exact ⟨hu.1,by linarith only [hu.2]⟩

lemma exact_value {p : Test n} (ho : Valid P c p) (hm : Maximum P c D x) :
    let l := (search p (steps D) (-radius D) (radius D)).1
    recover D l (l+margin D) = some x := by
  have he := bracket ho hm (steps D) _ _ hm.range.1 hm.range.2
  let l := (search p (steps D) (-radius D) (radius D)).1
  have e : (x-l)*2^steps D ≤ radius D - -radius D := he.2
  refine recover_spec hm.den he.1 ?_ ?_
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

end EllipsoidCut.Grid.Objective
