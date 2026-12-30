/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap07.section_7_5.ch7_sec7_5_theorem_7_26.SupportRows

/-! The homogeneous polar is full dimensional when the primal contains
no affine line. A sum of defining normals is a strictly decreasing form
on all nonzero recession directions. Used only in the correctness proof. -/
namespace EllipsoidCut.Grid.Support
open EncodingSize FixedQuery Homogeneous Opaque
open Truncate (directions)
open scoped Matrix
variable {n m k : ℕ}

def Pointed (P : Set (V n)) :=
  ∀ d ∈ directions P, -d ∈ directions P → d = 0

lemma form {A : Matrix (Fin m) (Fin n) ℚ} {b : Fin m → ℚ}
    (hne : (rational_matrix_polyhedron A b).Nonempty)
    (hp : Pointed (rational_matrix_polyhedron A b)) :
    ∃ a : V n, ∃ B : ℝ, (∀ x ∈ rational_matrix_polyhedron A b, a ⬝ᵥ x ≤ B) ∧
      ∀ d ∈ directions (rational_matrix_polyhedron A b), d ≠ 0 → a ⬝ᵥ d < 0 := by
  refine ⟨∑ i, realVec (A i),∑ i, (b i:ℝ),fun x hx => ?_,fun d hd h0 => ?_⟩
  · rw [sum_dotProduct]
    exact Finset.sum_le_sum fun i _ => (mem_rational_matrix_polyhedron _ _ _).mp hx i
  · have h (i) : realVec (A i) ⬝ᵥ d ≤ 0 := by
      rw [Truncate.directions_eq hne] at hd
      rw [← Rat.cast_zero (α:=ℝ)]
      exact (mem_rational_matrix_polyhedron _ _ _).mp hd i
    have hn : ∃ i, realVec (A i) ⬝ᵥ d < 0 := by
      by_contra! hg
      apply h0
      apply hp d hd
      rw [Truncate.directions_eq hne,mem_rational_matrix_polyhedron]
      intro i
      change realVec (A i) ⬝ᵥ (-d) ≤ ((0:ℚ):ℝ)
      rw [dotProduct_neg,Rat.cast_zero,neg_nonpos]; exact hg i
    obtain ⟨i,hi⟩ := hn
    rw [sum_dotProduct]
    exact Finset.sum_neg' (fun j _ => h j) ⟨i,Finset.mem_univ _,hi⟩

lemma strict {P : Set (V n)} (a : V n) (B : ℝ)
    (ha : ∀ x ∈ P, a ⬝ᵥ x ≤ B) (hd : ∀ d ∈ directions P, d ≠ 0 → a ⬝ᵥ d < 0) :
    ∃ u : V (n+1), (∀ i, |u i| < 2) ∧
      ∀ z ∈ perspective P, z ≠ 0 → z ⬝ᵥ u < z 0 := by
  let r := (1+|B|+‖a‖)⁻¹
  have hr : 0 < r := by unfold r; positivity
  let u : V (n+1) := Fin.cons 0 (r • a)
  have he : u 0 = 0 := by simp [u]
  have hu : rest u = r • a := by ext; simp [u,rest]
  refine ⟨u,fun i => ?_,fun z hz h0 => ?_⟩
  · cases i using Fin.cases with
    | zero => norm_num [he]
    | succ i =>
      change |rest u i| < 2
      rw [hu,Pi.smul_apply,smul_eq_mul,abs_mul,abs_of_pos hr,← Real.norm_eq_abs]
      unfold r
      rw [inv_mul_lt_iff₀ (by positivity)]
      linarith [norm_le_pi_norm a i,_root_.norm_nonneg a,abs_nonneg B]
  · rw [dot,he,mul_zero,zero_add,hu,smul_dotProduct,smul_eq_mul]
    rcases hz.1.eq_or_lt with h|h
    · have hn : rest z ≠ 0 := by
        intro hh
        apply h0
        funext i
        cases i using Fin.cases with
        | zero => exact h.symm
        | succ i => exact congrFun hh i
      rw [← h]
      exact mul_neg_of_pos_of_neg hr (hd _ (hz.2.1 h.symm) hn)
    · have ht := ha _ (hz.2.2 h)
      rw [dotProduct_smul,smul_eq_mul,inv_mul_le_iff₀ h] at ht
      unfold r
      rw [inv_mul_lt_iff₀ (by positivity)]
      apply ht.trans_lt
      rw [mul_comm (1+|B|+‖a‖)]
      exact mul_lt_mul_of_pos_left (by linarith [le_abs_self B,_root_.norm_nonneg a]) h

lemma full {P : Set (V n)} {A : Matrix (Fin m) (Fin n) ℚ} {b : Fin m → ℚ}
    (eq : P = rational_matrix_polyhedron A b) (hne : P.Nonempty) (hp : Pointed P)
    {v : Fin k → Vec (n+1)} (e : sectionP P = convexHull ℝ (Set.range fun i => realVec (v i))) :
    (interior (polar P)).Nonempty := by
  classical
  obtain ⟨a,B,ha,hd⟩ := form (A:=A) (b:=b) (eq ▸ hne) (eq ▸ hp)
  obtain ⟨u,hu,hs⟩ := strict a B (P:=P) (eq ▸ ha) (eq ▸ hd)
  let g := fun i => realVec (v i)
  let W := ⋂ i, {y : V (n+1) | |y i| < 2}
  let T := ⋂ i, {y : V (n+1) | g i = 0 ∨ g i ⬝ᵥ y < g i 0}
  have hw : IsOpen W := isOpen_iInter_of_finite fun _ => isOpen_lt (by fun_prop) continuous_const
  have ht : IsOpen T := by
    apply isOpen_iInter_of_finite
    intro i
    by_cases h : g i = 0
    · simp [h]
    · simp only [h,false_or]
      exact isOpen_lt (by unfold dotProduct; fun_prop) continuous_const
  rw [Replay.polar_region,support_eq eq hne e]
  refine ⟨u,interior_maximal ?_ (hw.inter ht) ⟨Set.mem_iInter.mpr hu,Set.mem_iInter.mpr ?_⟩⟩
  · rintro y ⟨h1,h2⟩
    refine ⟨(mem_rational_matrix_polyhedron _ _ _).mpr ?_,fun i => ?_⟩
    · intro i
      change g i ⬝ᵥ y ≤ g i 0
      rcases Set.mem_iInter.mp h2 i with hz|hz
      · simp [hz]
      · exact le_of_lt hz
    · rw [Nat.zero_add,pow_one]; exact le_of_lt (Set.mem_iInter.mp h1 i)
  · intro i
    have hi : g i ∈ sectionP P := by rw [e]; exact subset_convexHull ℝ _ ⟨i,rfl⟩
    exact or_iff_not_imp_left.mpr (hs _ hi.1)

end EllipsoidCut.Grid.Support
