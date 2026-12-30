/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap07.section_7_5.ch7_sec7_5_theorem_7_22.Constants.Vertex

/-! Both majorants can use K=0 and d=2. For a polyhedral vertex the
system already contains at least n rows. For the auxiliary section only
the denominator of the height is needed, even when there are no rows. -/
namespace Explicit722.Constants
open EllipsoidCut EllipsoidCut.Grid EncodingSize
open scoped Matrix
variable {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℚ} {b : Fin m → ℚ}

lemma major_sq (s : ℕ) : major 0 2 s = (s+1)^2 := by simp [major]

lemma matrix_lower (hm : n ≤ m) : 2*n*n ≤ length A b := by
  have hr (i : Fin m) (j : Fin n) : 2 ≤ rational (A i j) := by
    have := Nat.size_pos.mpr (A i j).den_pos
    rw [rational_eq]
    omega
  have h (i : Fin m) : n*2 ≤ rationalVector (A i) := by
    simpa [rationalVector] using Finset.sum_le_sum (s:=Finset.univ) (fun j _ => hr i j)
  have g : m*(n*2) ≤ ∑ i, rationalVector (A i) := by
    simpa using Finset.sum_le_sum (s:=Finset.univ) (fun i _ => h i)
  rw [show 2*n*n = n*(n*2) by ring]
  exact ((Nat.mul_le_mul_right _ hm).trans g).trans (Nat.le_add_right _ _)

lemma bounded_vertices (hb : Bornology.IsBounded (rational_matrix_polyhedron A b)) :
    let H := major 0 2 (n+length A b)
    ∃ k : ℕ, ∃ v : Fin k → Vec n,
      rational_matrix_polyhedron A b = convexHull ℝ (Set.range fun i => FixedQuery.realVec (v i)) ∧
      (∀ i, rationalVector (v i) ≤ H) ∧ k ≤ 2^countBits n H := by
  obtain ⟨d,hd,_,hint⟩ := clear_system A b
  refine vertex_list (convex_polyhedron_le_set_local _ _) (compact_matrix A b hb) ?_
  intro x hx
  obtain ⟨hm,v,e,hw⟩ := vertex hint hd hx
  refine ⟨v,e,(vec_le (fun j => (hw j).1)).trans ?_⟩
  have h := matrix_lower (A:=A) (b:=b) hm
  rw [major_sq]
  generalize length A b = L at *
  have g := Nat.mul_le_mul h (show n-1+L ≤ n+L by omega)
  nlinarith [Nat.le_mul_self n]

open Homogeneous Truncate
open FixedQuery (realVec)

lemma height {y : V (n+1)} (hy : y ∈ (sectionBody A b).extremePoints ℝ)
    (hp : 0 < y 0) : ((2:ℝ)^major 0 2 (n+length A b))⁻¹ ≤ y 0 := by
  obtain ⟨d,hd,hb,hint⟩ := clear_system A b
  unfold sectionBody at hy
  rw [region_eq] at hy
  obtain ⟨_,v,rfl,hv⟩ := vertex (section_integral hint hb) (by positivity) hy
  have hden : (v 0).den ≤ 2^major 0 2 (n+length A b) := by
    apply (hv 0).2.trans
    rw [major_sq,pow_two]
    apply Nat.pow_le_pow_right (by decide)
    apply Nat.mul_le_mul <;> omega
  have hpos : 0 < v 0 := by exact_mod_cast (show (0:ℝ) < v 0 from hp)
  have hd0 : 0 < ((v 0).den:ℝ) := by exact_mod_cast (v 0).den_pos
  have hn : (1:ℝ) ≤ (v 0).num := by exact_mod_cast (show (1:ℤ) ≤ _ from Rat.num_pos.mpr hpos)
  change _ ≤ (v 0:ℝ)
  rw [Rat.cast_def,← one_div]
  exact (one_div_le_one_div_of_le hd0 (by exact_mod_cast hden)).trans
    (div_le_div_of_nonneg_right hn hd0.le)

lemma projected {y : V (n+1)} (hy : y ∈ (sectionBody A b).extremePoints ℝ)
    (hp : 0 < y 0) :
    (y 0)⁻¹ • rest y ∈ Truncate.region (rational_matrix_polyhedron A b)
      (major 0 2 (n+length A b)) := by
  have h := (section_mem _ _ _).mp (mem_extremePoints_iff_left.mp hy).1
  constructor
  · apply (mem_rational_matrix_polyhedron _ _ _).mpr
    intro i
    change realVec (A i) ⬝ᵥ _ ≤ (b i:ℝ)
    rw [dotProduct_smul,smul_eq_mul,inv_mul_le_iff₀ hp]
    exact h.1.2 i
  · intro j
    rw [Pi.smul_apply,smul_eq_mul,abs_mul,abs_of_pos (inv_pos.mpr hp),pow_succ]
    have hi := one_div_le_one_div_of_le (by positivity) (height hy hp)
    rw [one_div,one_div,inv_inv] at hi
    exact mul_le_mul hi (h.2 j.succ) (abs_nonneg _) (by positivity)

/-- Apply the section argument to the actual extreme points, extending
the closed linear inequality through their closed convex hull. -/
lemma radius (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ) :
    Sufficient (rational_matrix_polyhedron A b) (major 0 2 (n+length A b)) := by
  have comp : IsCompact (sectionBody A b) ∧ Convex ℝ (sectionBody A b) := by
    have h := Truncate.bounded (rational_matrix_polyhedron (homogenize A b) 0) 0
    unfold sectionBody
    rw [region_eq] at h ⊢
    exact ⟨compact_matrix _ _ h,convex_polyhedron_le_set_local _ _⟩
  intro a β hf hr x hx
  obtain ⟨y,hy,hp,he⟩ := include_point hx
  have hu : a ⬝ᵥ rest y ≤ y 0 * β := by
    change y ∈ {z : V (n+1) | a ⬝ᵥ rest z ≤ z 0*β}
    rw [← closure_convexHull_extremePoints comp.1 comp.2] at hy
    refine closure_minimal (convexHull_min ?_ ?_) ?_ hy
    · intro w hw
      have hi := (mem_extremePoints_iff_left.mp hw).1
      change a ⬝ᵥ rest w ≤ w 0*β
      rcases ((section_mem _ _ _).mp hi).1.1.eq_or_lt with h|h
      · rw [← h,zero_mul]
        exact hr _ (at_zero ⟨x,hx⟩ hi h.symm)
      · have hf' := hf _ (projected hw h)
        rwa [dotProduct_smul,smul_eq_mul,inv_mul_le_iff₀ h] at hf'
    · intro u hu v hv r s hr hs _
      change a ⬝ᵥ (r • rest u+s • rest v) ≤ (r*u 0+s*v 0)*β
      rw [dotProduct_add,dotProduct_smul,dotProduct_smul,smul_eq_mul,smul_eq_mul,
        add_mul,mul_assoc,mul_assoc]
      exact add_le_add (mul_le_mul_of_nonneg_left hu hr) (mul_le_mul_of_nonneg_left hv hs)
    · exact isClosed_le (by unfold dotProduct rest; fun_prop) (by fun_prop)
  rwa [he,dotProduct_smul,smul_eq_mul,mul_le_mul_iff_right₀ hp] at hu

end Explicit722.Constants
