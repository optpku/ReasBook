/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap07.section_7_5.ch7_sec7_5_theorem_7_26.EmptyInput

/-! Homogeneous coordinates for the polar argument. A valid inequality
is represented by (t,a) with t + a·x ≤ 1. Normalizing it into the
coordinate box preserves strict separation. -/
namespace EllipsoidCut.Grid.Homogeneous
open EncodingSize FixedQuery
open scoped Matrix
variable {n m : ℕ}

def lift (x : Vec n) : Vec (n+1) := Fin.cons 1 x
def tail (a : Vec (n+1)) : Vec n := fun i => a i.succ
def rest (a : V (n+1)) : V n := fun i => a i.succ

lemma pair (x : Vec n) (u : V (n+1)) :
    realVec (lift x) ⬝ᵥ u = u 0 + rest u ⬝ᵥ realVec x := by
  rw [dotProduct_comm (rest u)]
  simp [realVec,lift,rest,dotProduct,Fin.sum_univ_succ]

lemma lift_bits (x : Vec n) : rationalVector (lift x) = rational 1+rationalVector x := by
  simp [lift,rationalVector_eq_sum,Fin.sum_univ_succ]

lemma split_bits (a : Vec (n+1)) : rationalVector a = rational (a 0)+rationalVector (tail a) := by
  simp [tail,rationalVector_eq_sum,Fin.sum_univ_succ]

lemma tail_bits (a : Vec (n+1)) : rationalVector (tail a) ≤ rationalVector a :=
  (Nat.le_add_left _ _).trans_eq (split_bits a).symm

def signs (n : ℕ) : Fin (n+n) → Vec n :=
  Fin.append (fun i => Pi.single i (1/2)) (fun i => Pi.single i (-(1/2)))

def box (n : ℕ) := {u : V n | ∀ j, |u j| ≤ 2}

lemma box_eq (u : V n) :
    u ∈ box n ↔ ∀ i, realVec (signs n i) ⬝ᵥ u ≤ 1 := by
  have dot (i : Fin n) (z : ℚ) : realVec (Pi.single i z) ⬝ᵥ u = z*u i := by
    simp [realVec,Pi.single_apply,dotProduct,apply_ite Rat.cast,ite_mul]
  constructor
  · intro h i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · rw [signs,Fin.append_left,dot]
      push_cast
      linarith [(abs_le.mp (h j)).2]
    · rw [signs,Fin.append_right,dot]
      push_cast
      linarith [(abs_le.mp (h j)).1]
  · intro h j
    have hl := h (Fin.castAdd n j)
    have hr := h (Fin.natAdd n j)
    rw [signs,Fin.append_left,dot] at hl
    rw [signs,Fin.append_right,dot] at hr
    push_cast at hl hr
    exact abs_le.mpr ⟨by linarith,by linarith⟩

lemma sign_bits (i : Fin (n+n)) (j : Fin n) : rational (signs n i j) ≤ 25 := by
  have hh : rational (1/2) ≤ 25 := by
    have h := ((Cell.read_safe (x:=1) (s:=3) (by decide)).div (Cell.read_safe (x:=2) (s:=4) (by decide))).1
    simp only [Cell.div_val,Cell.read] at h
    omega
  refine Fin.addCases (fun k => ?_) (fun k => ?_) i
  · rw [signs,Fin.append_left,Pi.single_apply]; split <;> [exact hh; decide]
  · rw [signs,Fin.append_right,Pi.single_apply]; split
    · rw [Cell.neg_size]; exact hh
    · decide

def polar (P : Set (V n)) :=
  {u : V (n+1) | u ∈ box (n+1) ∧ ∀ x ∈ P, u 0 + rest u ⬝ᵥ x ≤ 1}

lemma bounded (P : Set (V n)) : Bornology.IsBounded (polar P) := by
  apply isBounded_iff_forall_norm_le.mpr
  exact ⟨2,fun u hu => (pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun j =>
    by simpa [Real.norm_eq_abs] using hu.1 j⟩

def vertices (v : Fin m → Vec n) : Fin ((n+1+(n+1))+m) → Vec (n+1) :=
  Fin.append (signs (n+1)) (lift ∘ v)

lemma polar_eq {P : Set (V n)} {v : Fin m → Vec n}
    (e : P = convexHull ℝ (Set.range fun i => realVec (v i))) :
    polar P = dual (convexHull ℝ (Set.range fun j => realVec (vertices v j))) := by
  rw [dual_eq rfl]
  ext u
  rw [mem_rational_matrix_polyhedron]
  constructor
  · intro h i
    change realVec (vertices v i) ⬝ᵥ u ≤ ((1:ℚ):ℝ)
    rw [Rat.cast_one]
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · rw [vertices,Fin.append_left]
      exact (box_eq u).mp h.1 j
    · rw [vertices,Fin.append_right,Function.comp_apply,pair]
      exact h.2 _ (by rw [e]; exact subset_convexHull ℝ _ ⟨j,rfl⟩)
  · intro h
    have ha (i) : realVec (vertices v i) ⬝ᵥ u ≤ 1 := by
      rw [← Rat.cast_one (α:=ℝ)]
      exact h i
    refine ⟨(box_eq u).mpr (fun j => ?_),fun x hx => ?_⟩
    · simpa [vertices] using ha (Fin.castAdd m j)
    · change x ∈ {y | u 0 + rest u ⬝ᵥ y ≤ 1}
      rw [e] at hx
      refine convexHull_min ?_ ?_ hx
      · rintro _ ⟨j,rfl⟩
        simpa [vertices,pair] using ha (Fin.natAdd (n+1+(n+1)) j)
      · intro x hx y hy a b ha hb hab
        simp only [Set.mem_setOf_eq,dotProduct_add,dotProduct_smul,smul_eq_mul] at hx hy ⊢
        linarith only [congrArg (fun t : ℝ => t * u 0) hab,hab,
          mul_le_mul_of_nonneg_left hx ha,mul_le_mul_of_nonneg_left hy hb]

theorem polar_family {ι : Type*} {len dim : ι → ℕ} {P : ∀ i, Set (V (dim i))}
    (h : IsWellDescribedFamily len dim P) (hb : ∀ i, Bornology.IsBounded (P i)) :
    IsWellDescribedFamily (fun i => len i+1) (fun i => dim i+1) (fun i => polar (P i)) ∧
    ∀ i, (0:V (dim i+1)) ∈ interior (polar (P i)) := by
  obtain ⟨π,hπ⟩ := family_generators h
  obtain ⟨_,hd⟩ := (isWellDescribedFamily_iff _ _ _).mp h
  constructor
  · refine (isWellDescribedFamily_iff _ _ _).mpr ⟨π+25,fun i => ?_⟩
    obtain ⟨m,v,e,w,_⟩ := hπ i (hb i)
    refine ⟨Nat.succ_le_succ (hd i).1,_,Matrix.of (vertices v),fun _ => 1,
      (polar_eq e).trans (dual_eq rfl),fun j k => ?_,fun _ => ?_⟩
    · rw [Polynomial.eval_add,Polynomial.eval_ofNat]
      change rational (vertices v j k) ≤ _
      refine Fin.addCases (fun a => ?_) (fun a => ?_) j
      · rw [vertices,Fin.append_left]
        have := sign_bits a k
        omega
      · rw [vertices,Fin.append_right,Function.comp_apply]
        apply (coord_bits _ _).trans
        rw [lift_bits]
        have := (w a).trans (poly_mono π (Nat.le_add_right (len i) 1))
        have : rational 1 = 3 := by decide
        omega
    · rw [Polynomial.eval_add,Polynomial.eval_ofNat]
      exact (show rational 1 ≤ 25 by decide).trans (Nat.le_add_left _ _)
  · intro i
    obtain ⟨m,v,e,_⟩ := hπ i (hb i)
    rw [polar_eq e]
    exact dual_interior rfl

end EllipsoidCut.Grid.Homogeneous
