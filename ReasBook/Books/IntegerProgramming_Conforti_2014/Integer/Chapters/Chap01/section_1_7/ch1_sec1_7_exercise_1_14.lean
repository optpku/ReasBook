/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import Mathlib
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap01.section_1_4.ch1_sec1_4_proposition_1_11

/-! Exercises 1.14–1.16. Interpolate between the same two consecutive
integer slices in all continuous coordinates. On each slice surplus
height is unrestricted. The chord spanning the kink yields one extra
linear inequality per nonnegative continuous variable. -/

namespace IntegerSlices

def integral (x : ℝ) := ∃ z : ℤ, x = z

def facets (b x y : ℝ) : Prop :=
  0 ≤ y ∧ b ≤ x + y ∧ (b - ⌊b⌋) * ((⌊b⌋ : ℝ) + 1 - x) ≤ y

lemma valid {b x y : ℝ} (hx : integral x) (hy : 0 ≤ y) (h : b ≤ x + y) :
    facets b x y := by
  obtain ⟨z, rfl⟩ := hx
  refine ⟨hy, h, ?_⟩
  rcases le_or_gt z ⌊b⌋ with hl|hr
  · have e : (z : ℝ) ≤ ⌊b⌋ := by exact_mod_cast hl
    nlinarith [mul_nonneg (sub_nonneg.mpr (Int.lt_floor_add_one b).le) (sub_nonneg.mpr e)]
  · have e : (⌊b⌋ : ℝ)+1 ≤ z := by exact_mod_cast (show ⌊b⌋+1 ≤ z by omega)
    exact le_trans (mul_nonpos_of_nonneg_of_nonpos
      (sub_nonneg.mpr (Int.floor_le b)) (sub_nonpos.mpr e)) hy

lemma combine {b x y X Y a c : ℝ} (p : facets b x y) (q : facets b X Y)
    (ha : 0 ≤ a) (hc : 0 ≤ c) (hs : a+c = 1) :
    facets b (a*x+c*X) (a*y+c*Y) := by
  obtain ⟨p₁, p₂, p₃⟩ := p
  obtain ⟨q₁, q₂, q₃⟩ := q
  refine ⟨add_nonneg (mul_nonneg ha p₁) (mul_nonneg hc q₁), ?_, ?_⟩
  · linear_combination a*p₂ + c*q₂ - b*hs
  · linear_combination a*p₃ + c*q₃ - (b - ⌊b⌋) * ((⌊b⌋ : ℝ)+1)*hs

lemma interpolate {b x y : ℝ} (hf : facets b x y) :
    ∃ u v : ℝ, 0 ≤ u ∧ b ≤ (⌊x⌋ : ℝ) + u ∧ 0 ≤ v ∧ b ≤ (⌊x⌋ : ℝ)+1 + v ∧
      (1-(x-⌊x⌋))*u + (x-⌊x⌋)*v = y := by
  let z := (⌊x⌋ : ℝ)
  let u := max (b-z) 0
  let v := max (b-(z+1)) 0
  let t := x-z
  have h : (1-t)*u+t*v ≤ y := by
    rcases lt_trichotomy ⌊x⌋ ⌊b⌋ with hl|he|hr
    · have hz : z + 1 ≤ (⌊b⌋ : ℝ) := by
        unfold z
        exact_mod_cast (show ⌊x⌋ + 1 ≤ ⌊b⌋ by omega)
      have hh := hz.trans (Int.floor_le b)
      dsimp [u, v, t]
      rw [max_eq_left (by linarith : 0 ≤ b-z), max_eq_left (by linarith : 0 ≤ b-(z+1))]
      linarith [hf.2.1]
    · have hz : z = (⌊b⌋ : ℝ) := by simp [z, he]
      dsimp [u, v, t]
      rw [hz, max_eq_left (sub_nonneg.mpr (Int.floor_le b)),
        max_eq_right (sub_nonpos.mpr (Int.lt_floor_add_one b).le)]
      linarith [hf.2.2]
    · have hz : (⌊b⌋ : ℝ) + 1 ≤ z := by
        unfold z
        exact_mod_cast (show ⌊b⌋ + 1 ≤ ⌊x⌋ by omega)
      have hh := (Int.lt_floor_add_one b).le.trans hz
      dsimp [u, v]
      rw [max_eq_right (by linarith : b-z ≤ 0), max_eq_right (by linarith : b-(z+1) ≤ 0)]
      simpa using hf.1
  let s := y - ((1-t)*u+t*v)
  have hs : 0 ≤ s := sub_nonneg.mpr h
  refine ⟨u+s, v+s, add_nonneg (le_max_right _ _) hs, ?_,
    add_nonneg (le_max_right _ _) hs, ?_, ?_⟩
  · change b ≤ z + (u+s)
    linarith [show b-z ≤ u from le_max_left _ _]
  · change b ≤ z + 1 + (v+s)
    linarith [show b-(z+1) ≤ v from le_max_left _ _]
  · change (1-t)*(u+s) + t*(v+s) = y
    unfold s
    ring

lemma mix {E : Type*} [AddCommGroup E] [Module ℝ E] {S : Set E} {p q r : E}
    (x : ℝ) (hp : p ∈ S) (hq : q ∈ S)
    (hr : (1-(x-⌊x⌋)) • p + (x-⌊x⌋) • q = r) : r ∈ convexHull ℝ S := by
  rw [← hr]
  exact convex_convexHull ℝ S (subset_convexHull ℝ S hp) (subset_convexHull ℝ S hq)
    (by linarith [Int.lt_floor_add_one x]) (by linarith [Int.floor_le x]) (by ring)

lemma avg_lb {d x X a c : ℝ} (p : d ≤ x) (q : d ≤ X)
    (ha : 0 ≤ a) (hc : 0 ≤ c) (hs : a+c=1) : d ≤ a*x+c*X := by
  linear_combination a*p + c*q - d*hs

lemma next (z : ℤ) : integral ((z:ℝ)+1) := ⟨z+1, by simp⟩

/-- Exercise 1.15, parts 1 and 4. Part 1 is d = 0. -/
theorem exercise_1_15_nonnegative (b d : ℝ) :
    convexHull ℝ {p : ℝ × ℝ | integral p.1 ∧ d ≤ p.1 ∧ 0 ≤ p.2 ∧ b ≤ p.1 + p.2} =
      {p | (⌈d⌉:ℝ) ≤ p.1 ∧ facets b p.1 p.2} := by
  apply Set.Subset.antisymm
  · refine convexHull_min ?_ ?_
    · rintro ⟨x,y⟩ ⟨hx, hd, hy, hb⟩
      refine ⟨?_, valid hx hy hb⟩
      obtain ⟨z, hz⟩ := hx
      rw [hz] at hd ⊢
      exact Int.cast_le.mpr (Int.ceil_le.mpr hd)
    · rintro p ⟨hp, fp⟩ q ⟨hq, fq⟩ a c ha hc hs
      exact ⟨avg_lb hp hq ha hc hs, combine fp fq ha hc hs⟩
  · rintro ⟨x,y⟩ ⟨hd,hf⟩
    obtain ⟨u,v,hu,pu,hv,pv,eq⟩ := interpolate (x := x) (y := y) hf
    have hl : d ≤ (⌊x⌋ : ℝ) := (Int.le_ceil d).trans (Int.cast_le.mpr (Int.le_floor.mpr hd))
    refine mix (p := ((⌊x⌋:ℝ),u)) (q := ((⌊x⌋:ℝ)+1,v)) x
      ⟨⟨⌊x⌋,rfl⟩, hl, hu, pu⟩ ⟨next _, by dsimp; linarith, hv, pv⟩ ?_
    exact Prod.ext (by simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]; ring) eq

/-- Exercise 1.15, parts 2 and 3. There is no kink for a free y. -/
theorem exercise_1_15_free (b d : ℝ) :
    convexHull ℝ {p : ℝ × ℝ | integral p.1 ∧ d ≤ p.1 ∧ b ≤ p.1 + p.2} =
      {p | (⌈d⌉:ℝ) ≤ p.1 ∧ b ≤ p.1 + p.2} := by
  apply Set.Subset.antisymm
  · refine convexHull_min ?_ ?_
    · rintro p ⟨⟨z,hz⟩, hd, hb⟩
      refine ⟨?_, hb⟩
      rw [hz] at hd ⊢
      exact Int.cast_le.mpr (Int.ceil_le.mpr hd)
    · rintro p ⟨hp, fp⟩ q ⟨hq, fq⟩ a c ha hc hs
      refine ⟨avg_lb hp hq ha hc hs, ?_⟩
      change b ≤ a*p.1 + c*q.1 + (a*p.2 + c*q.2)
      linarith [avg_lb fp fq ha hc hs]
  · rintro ⟨x,y⟩ ⟨hd,hf⟩
    change b ≤ x + y at hf
    have hl : d ≤ (⌊x⌋ : ℝ) := (Int.le_ceil d).trans (Int.cast_le.mpr (Int.le_floor.mpr hd))
    refine mix (p := ((⌊x⌋:ℝ),x+y-⌊x⌋)) (q := ((⌊x⌋:ℝ)+1,x+y-⌊x⌋-1)) x
      ⟨⟨⌊x⌋,rfl⟩, hl, by dsimp; linarith⟩ ⟨next _, by dsimp; linarith, by dsimp; linarith⟩ ?_
    ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring

/-- Exercise 1.16. Both continuous coordinates interpolate using the
same endpoints and the same weights. -/
theorem exercise_1_16 (b₁ b₂ : ℝ) :
    convexHull ℝ {p : ℝ × ℝ × ℝ | integral p.1 ∧ 0 ≤ p.1 ∧
      0 ≤ p.2.1 ∧ b₁ ≤ p.1 + p.2.1 ∧ 0 ≤ p.2.2 ∧ b₂ ≤ p.1 + p.2.2} =
    {p | 0 ≤ p.1 ∧ facets b₁ p.1 p.2.1 ∧ facets b₂ p.1 p.2.2} := by
  apply Set.Subset.antisymm
  · refine convexHull_min ?_ ?_
    · rintro p ⟨hi, hx, hy, h₁, hz, h₂⟩
      exact ⟨hx, valid hi hy h₁, valid hi hz h₂⟩
    · rintro p ⟨hp, fp, gp⟩ q ⟨hq, fq, gq⟩ a c ha hc hs
      exact ⟨avg_lb hp hq ha hc hs, combine fp fq ha hc hs, combine gp gq ha hc hs⟩
  · rintro ⟨x,y,z⟩ ⟨hx,hf,hg⟩
    obtain ⟨u,v,hu,pu,hv,pv,eq⟩ := interpolate (x := x) (y := y) hf
    obtain ⟨w,r,hw,pw,hr,pr,eq'⟩ := interpolate (x := x) (y := z) hg
    have hl : (0:ℝ) ≤ ⌊x⌋ := by exact_mod_cast Int.floor_nonneg.mpr (show 0 ≤ x from hx)
    refine mix (p := ((⌊x⌋:ℝ),u,w)) (q := ((⌊x⌋:ℝ)+1,v,r)) x
      ⟨⟨⌊x⌋,rfl⟩, hl, hu, pu, hw, pw⟩ ⟨next _, by dsimp; linarith, hv, pv, hr, pr⟩ ?_
    exact Prod.ext (by simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]; ring) (Prod.ext eq eq')


lemma interpolate_scaled {b x y c : ℝ} (hc : 0 ≤ c) (hy : 0 ≤ y)
    (hf : facets b x (c*y)) :
    ∃ u v : ℝ, 0 ≤ u ∧ b ≤ (⌊x⌋ : ℝ) + c*u ∧ 0 ≤ v ∧ b ≤ (⌊x⌋ : ℝ)+1 + c*v ∧
      (1-(x-⌊x⌋))*u + (x-⌊x⌋)*v = y := by
  obtain ⟨u,v,hu,pu,hv,pv,e⟩ := interpolate hf
  rcases hc.eq_or_lt with hz|hp
  · subst c
    have hpos : 0 < 1-(x-⌊x⌋) := by linarith [Int.lt_floor_add_one x]
    have hu0 : u = 0 := by
      by_contra! h
      have h₁ := mul_pos hpos (lt_of_le_of_ne hu (Ne.symm h))
      have h₂ := mul_nonneg (sub_nonneg.mpr (Int.floor_le x)) hv
      linarith
    refine ⟨y, y, hy, ?_, hy, ?_, by ring⟩ <;> linarith
  · refine ⟨u/c, v/c, div_nonneg hu hc, ?_, div_nonneg hv hc, ?_, ?_⟩
    · rwa [mul_div_cancel₀ _ hp.ne']
    · rwa [mul_div_cancel₀ _ hp.ne']
    · field_simp
      linarith

/-- Exercise 1.14. Write z=-x, w=cy. The same inequalities cover c=0. -/
theorem exercise_1_14 (b c : ℝ) (hc : 0 ≤ c) :
    convexHull ℝ {p : ℝ × ℝ | integral p.1 ∧ 0 ≤ p.2 ∧ p.1-c*p.2 ≤ b} =
      {p | 0 ≤ p.2 ∧ facets (-b) (-p.1) (c*p.2)} := by
  apply Set.Subset.antisymm
  · refine convexHull_min ?_ ?_
    · rintro p ⟨⟨z,hz⟩, hy, hh⟩
      exact ⟨hy, valid ⟨-z, by simp [hz]⟩ (mul_nonneg hc hy) (by linarith)⟩
    · rintro p ⟨hp, fp⟩ q ⟨hq, fq⟩ a k ha hk hs
      refine ⟨avg_lb hp hq ha hk hs, ?_⟩
      change facets (-b) (-(a*p.1+k*q.1)) (c*(a*p.2+k*q.2))
      rw [show -(a*p.1+k*q.1) = a*(-p.1)+k*(-q.1) by ring,
        show c*(a*p.2+k*q.2) = a*(c*p.2)+k*(c*q.2) by ring]
      exact combine fp fq ha hk hs
  · rintro ⟨x,y⟩ ⟨hy,hf⟩
    obtain ⟨u,v,hu,pu,hv,pv,eq⟩ :=
      interpolate_scaled (x := -x) (y := y) hc hy hf
    refine mix (p := (-(⌊-x⌋:ℝ),u)) (q := (-((⌊-x⌋:ℝ)+1),v)) (-x)
      ⟨⟨-⌊-x⌋, by simp⟩, hu, by dsimp; linarith⟩
      ⟨⟨-(⌊-x⌋+1), by simp⟩, hv, by dsimp; linarith⟩ ?_
    exact Prod.ext (by simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]; ring) eq

end IntegerSlices

/-- Exercise 1.17, including the empty set and infinite sets. -/
theorem exercise_1_17 {n : ℕ} (S : Set (Fin n → ℝ)) :
    let C := {x | ∃ m : ℕ, ∃ s : Fin m → Fin n → ℝ, ∃ w : Fin m → ℝ,
      (∀ i, s i ∈ S) ∧ (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧ ∑ i, w i • s i = x}
    Convex ℝ C ∧ S ⊆ C := by
  dsimp only
  rw [← convexHull_eq_setOf_exists_fin]
  exact ⟨convex_convexHull ℝ S, subset_convexHull ℝ S⟩
