/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap07.section_7_5.ch7_sec7_5_theorem_7_26.BoundedReverse

/-! In dimension one all nonzero rows yield short rational endpoints.
In the selected orientation, the maximum on the truncated interval
is either such an endpoint or the right boundary with a feasible ray. -/
namespace EllipsoidCut.Grid.Axis
open EncodingSize FixedQuery
open scoped Matrix

inductive Result (n : ℕ)
  | empty
  | finite (x : Vec n) (v : ℚ)
  | ray (x d : Vec n)

def Correct {n : ℕ} (P : Set (V n)) (c : Vec n) : Result n → Prop
  | .empty => P = ∅
  | .finite x v => Optimizes P c (.vertex x) ∧ v = c ⬝ᵥ x
  | .ray x d => realVec x ∈ P ∧ 0 < realVec c ⬝ᵥ realVec d ∧
      ∀ z ∈ P, ∀ t : ℝ, 0 ≤ t → z+t • realVec d ∈ P

def point (d x : ℚ) : Vec 1 := fun _ => d*x
def direction (c : Vec 1) : ℚ := if c 0 < 0 then -1 else 1
def radius (D : ℕ) := (2:ℚ)^(D+1)
def bits (L : ℕ) := 2*(L+(2*(L+3)+3)+2)+3

lemma small_dir {d : ℚ} (h : d = 1 ∨ d = -1) : rational d ≤ 3 := by
  rcases h with rfl|rfl <;> decide

lemma oriented (c : Vec 1) : direction c = 1 ∨ direction c = -1 := by
  unfold direction
  split <;> simp

lemma product (c : Vec 1) : 0 ≤ (c 0:ℝ)*direction c ∧
    (c 0 ≠ 0 → 0 < (c 0:ℝ)*direction c) := by
  unfold direction
  split
  · rename_i h
    have hh : (c 0:ℝ) < 0 := by exact_mod_cast h
    simp [hh,hh.le]
  · rename_i h
    have hh : 0 ≤ (c 0:ℝ) := by exact_mod_cast le_of_not_gt h
    simp only [Rat.cast_one,mul_one]
    exact ⟨hh,fun hn => lt_of_le_of_ne hh (by exact_mod_cast Ne.symm hn)⟩

lemma undo {d : ℚ} (h : d = 1 ∨ d = -1) (a x : ℝ) :
    a*d*((d:ℝ)*x) = a*x := by
  rcases h with rfl|rfl <;> simp

structure Target (P : Set (V 1)) (d : ℚ) (D : ℕ) (x : ℚ) : Prop where
  mem : realVec (point d x) ∈ P
  range : -radius D ≤ x ∧ x ≤ radius D
  den : x.den ≤ 2^D
  upper : ∀ y : ℚ, realVec (point d y) ∈ P → y ≤ radius D → y ≤ x
  opt : x ≠ radius D → ∀ z ∈ P, (d:ℝ)*z 0 ≤ x
  recession : x = radius D → ∀ z ∈ P, ∀ t : ℝ, 0 ≤ t → z+t • realVec (fun _ => d) ∈ P

lemma coordinates {m : ℕ} (A : Matrix (Fin m) (Fin 1) ℚ) (b : Fin m → ℚ) (z : V 1) :
    z ∈ rational_matrix_polyhedron A b ↔ ∀ i, (A i 0:ℝ)*z 0 ≤ b i := by
  rw [mem_rational_matrix_polyhedron]
  apply forall_congr'
  intro i
  simp [Matrix.mulVec,dotProduct]

lemma target {m L : ℕ} {A : Matrix (Fin m) (Fin 1) ℚ} {b : Fin m → ℚ}
    (ha : ∀ i j, rational (A i j) ≤ L) (hb : ∀ i, rational (b i) ≤ L)
    (hne : (rational_matrix_polyhedron A b).Nonempty)
    {d : ℚ} (hd : d=1 ∨ d= -1) :
    ∃ x, Target (rational_matrix_polyhedron A b) d (bits L) x := by
  let D := bits L
  let R := radius D
  let a := fun i => A i 0*d
  let r := fun i => b i/a i
  have hw (i) : rational (r i) ≤ D := by
    have h := ((Cell.read_safe (hb i)).div
      ((Cell.read_safe (ha i 0)).mul (Cell.read_safe (small_dir hd)))).1
    simpa [r,a,bits,D,Cell.read] using h
  have bound (i) : -R < r i ∧ r i < R := by
    have h : |r i| ≤ (2:ℚ)^D := by exact_mod_cast abs_le_pow (hw i)
    exact abs_lt.mp (h.trans_lt (by unfold R radius; rw [pow_succ]; linarith [pow_pos (by decide : (0:ℚ)<2) D]))
  obtain ⟨z,hz⟩ := hne
  have le (i) (y) (hy : y ∈ rational_matrix_polyhedron A b) :
      (a i:ℝ)*((d:ℝ)*y 0) ≤ b i := by
    rw [show (a i:ℝ) = (A i 0:ℝ)*d by simp [a],undo hd]
    exact (coordinates A b y).mp hy i
  have hi (i) (h : 0 < a i) (y) (hy : y ∈ rational_matrix_polyhedron A b) :
      (d:ℝ)*y 0 ≤ r i := by
    simp only [r,Rat.cast_div]
    rw [le_div_iff₀ (by exact_mod_cast h),mul_comm]
    exact le i y hy
  have feasible (x : ℚ) (up : ∀ i, 0 < a i → x ≤ r i)
      (lo : ∀ i, a i < 0 → r i ≤ x) : realVec (point d x) ∈ rational_matrix_polyhedron A b := by
    apply (coordinates _ _ _).mpr
    intro i
    change (A i 0:ℝ)*((d*x:ℚ):ℝ) ≤ b i
    rw [Rat.cast_mul,← mul_assoc,← Rat.cast_mul]
    change (a i:ℝ)*x ≤ b i
    rcases lt_trichotomy (a i) 0 with h|h|h
    · exact_mod_cast (show a i*x ≤ b i by rw [mul_comm]; exact (div_le_iff_of_neg h).mp (lo i h))
    · have hz' := le i z hz
      simpa [h] using hz'
    · exact_mod_cast (show a i*x ≤ b i by rw [mul_comm]; exact (le_div_iff₀ h).mp (up i h))
  let I := Finset.univ.filter fun i => 0 < a i
  by_cases he : I.Nonempty
  · obtain ⟨i,hi',hm⟩ := Finset.exists_min_image I r he
    have pos := (Finset.mem_filter.mp hi').2
    have hm' : realVec (point d (r i)) ∈ rational_matrix_polyhedron A b := by
      apply feasible _ (fun j hj => hm j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩))
      intro j hj
      have hl : (r j:ℝ) ≤ (d:ℝ)*z 0 := by
        simp only [r,Rat.cast_div]
        rw [div_le_iff_of_neg (by exact_mod_cast hj),mul_comm]
        exact le j z hz
      exact_mod_cast hl.trans (hi i pos z hz)
    refine ⟨r i,hm',⟨(bound i).1.le,(bound i).2.le⟩,?_,?_,fun _ => hi i pos,
      fun e => False.elim ((bound i).2.ne e)⟩
    · have h := hw i
      rw [rational_eq] at h
      exact (Nat.size_le.mp (show (r i).den.size ≤ D by omega)).le
    · intro y hy _
      have h := hi i pos _ hy
      change (d:ℝ)*((d*y:ℚ):ℝ) ≤ _ at h
      rw [Rat.cast_mul,show (d:ℝ)*((d:ℝ)*y) = y by simpa using undo hd 1 y] at h
      exact_mod_cast h
  · have nonpos (i) : a i ≤ 0 := le_of_not_gt fun h =>
      he ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩⟩
    refine ⟨R,feasible _ (fun i h => False.elim ((nonpos i).not_gt h)) (fun i _ => (bound i).2.le),
      ⟨by unfold radius; exact neg_le_self (by positivity),le_rfl⟩,?_,fun _ _ hy => hy,
      fun h => False.elim (h rfl),?_⟩
    · simp only [R,radius,← Nat.cast_ofNat (R:=ℚ) (n:=2),← Nat.cast_pow,Rat.den_natCast]
      exact Nat.one_le_two_pow
    · intro _ y hy t ht
      apply (coordinates _ _ _).mpr
      intro i
      have hh : (A i 0:ℝ)*d ≤ 0 := by exact_mod_cast nonpos i
      simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,realVec,mul_add]
      exact (add_le_of_nonpos_right (by rw [mul_left_comm]; exact mul_nonpos_of_nonneg_of_nonpos ht hh)).trans
        ((coordinates _ _ _).mp hy i)

end EllipsoidCut.Grid.Axis
