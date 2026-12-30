/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap07.section_7_5.ch7_sec7_5_theorem_7_26.OpaqueForward

/-! Uniform descriptions of the bounded polar for arbitrary nonempty
polyhedra, including those containing affine lines. The section
generators witness the size bound and are not input to the algorithm. -/
namespace EllipsoidCut.Grid.Support
open EncodingSize FixedQuery Homogeneous Opaque
open Truncate (directions)
open scoped Matrix
variable {n m k : ℕ}

lemma support_direction {P : Set (V n)} (hne : P.Nonempty) {u : V (n+1)}
    (hu : u ∈ Replay.support P) {d : V n} (hd : d ∈ directions P) :
    rest u ⬝ᵥ d ≤ 0 := by
  obtain ⟨x,hx⟩ := hne
  apply Slack.slope (u:=u 0+rest u ⬝ᵥ x) (w:=1)
  intro t ht
  have h := hu _ (hd _ hx t ht)
  rwa [dotProduct_add,dotProduct_smul,smul_eq_mul,← add_assoc] at h

lemma dot (z u : V (n+1)) :
    z ⬝ᵥ u = z 0*u 0+rest u ⬝ᵥ rest z := by
  rw [dotProduct_comm (rest u)]
  simp [rest,dotProduct,Fin.sum_univ_succ]

lemma support_le {P : Set (V n)} (hne : P.Nonempty) {u z : V (n+1)}
    (hu : u ∈ Replay.support P) (hz : z ∈ perspective P) :
    z ⬝ᵥ u ≤ z 0 := by
  rw [dot]
  rcases hz.1.eq_or_lt with h|h
  · rw [← h,zero_mul,zero_add]
    exact support_direction hne hu (hz.2.1 h.symm)
  · have he := hu _ (hz.2.2 h)
    rw [dotProduct_smul,smul_eq_mul,← le_sub_iff_add_le',inv_mul_le_iff₀ h] at he
    linarith only [he]

lemma support_eq {A : Matrix (Fin m) (Fin n) ℚ} {b : Fin m → ℚ} {P : Set (V n)}
    (e : P = rational_matrix_polyhedron A b) (hne : P.Nonempty)
    {v : Fin k → Vec (n+1)} (he : sectionP P = convexHull ℝ (Set.range fun i => realVec (v i))) :
    Replay.support P = rational_matrix_polyhedron (Matrix.of v) (fun i => v i 0) := by
  ext u
  rw [mem_rational_matrix_polyhedron]
  change _ ↔ ∀ i, realVec (v i) ⬝ᵥ u ≤ realVec (v i) 0
  constructor
  · intro h i
    have hi : realVec (v i) ∈ sectionP P := by
      rw [he]; exact subset_convexHull ℝ _ ⟨i,rfl⟩
    exact support_le hne h hi.1
  · intro h x hx
    have hs : sectionP P ⊆ {z : V (n+1) | z ⬝ᵥ u ≤ z 0} := by
      rw [he]
      refine convexHull_min ?_ ?_
      · rintro _ ⟨j,rfl⟩
        exact h j
      · intro a ha c hc r s hr ht _
        simp only [Set.mem_setOf_eq,add_dotProduct,smul_dotProduct,Pi.add_apply,Pi.smul_apply,
          smul_eq_mul] at ha hc ⊢
        exact add_le_add (mul_le_mul_of_nonneg_left ha hr) (mul_le_mul_of_nonneg_left hc ht)
    rw [e] at hx
    obtain ⟨z,hz,hp,hd⟩ := Truncate.include_point hx
    have hz' : z ∈ sectionP P := by
      rw [sectionP,e,cone_eq (e ▸ hne)]
      exact hz
    have hu : z ⬝ᵥ u ≤ z 0 := hs hz'
    rw [dot,hd,dotProduct_smul,smul_eq_mul,← mul_add] at hu
    exact (mul_le_mul_iff_right₀ hp).mp (by simpa only [mul_one] using hu :
      z 0*(u 0+rest u ⬝ᵥ x) ≤ z 0*1)

theorem polar_description {ι : Type*} {len dim : ι → ℕ} {P : ∀ i, Set (V (dim i))}
    (h : IsWellDescribedFamily len dim P) (hne : ∀ i, (P i).Nonempty) :
    IsWellDescribedFamily (fun i => len i+1) (fun i => dim i+1) (fun i => polar (P i)) := by
  have hs := Truncate.region_family (Opaque.cone_family h hne)
    (Rate.const (fun i => len i+1) 0)
  obtain ⟨a,ha⟩ := family_generators hs
  obtain ⟨_,hd⟩ := (isWellDescribedFamily_iff _ _ _).mp h
  have hw : IsWellDescribedFamily (fun i => len i+1) (fun i => dim i+1)
      (fun i => Replay.support (P i)) := by
    refine (isWellDescribedFamily_iff _ _ _).mpr ⟨a,fun i => ?_⟩
    obtain ⟨hl,m,A,b,e,_⟩ := hd i
    obtain ⟨k,v,hv,w,_⟩ := ha i (Truncate.bounded _ _)
    exact ⟨Nat.succ_le_succ hl,k,Matrix.of v,fun j => v j 0,support_eq e (hne i) hv,
      fun j t => (coord_bits (v j) t).trans (w j),fun j => (coord_bits _ 0).trans (w j)⟩
  simp only [Replay.polar_region]
  exact Truncate.region_family hw (Rate.const _ 0)

end EllipsoidCut.Grid.Support
