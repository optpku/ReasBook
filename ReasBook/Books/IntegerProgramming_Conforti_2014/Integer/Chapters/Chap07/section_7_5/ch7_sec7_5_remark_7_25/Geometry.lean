/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap07.section_7_5.ch7_sec7_5_theorem_7_26.Truncation

/-! Valid inequalities for a finite point and ray description. We use
Theorem 3.13 only to separate a point outside this sum by a real row. -/
namespace Remark725
open EncodingSize EllipsoidCut EllipsoidCut.Grid
open FixedQuery (realVec)
open scoped Matrix Pointwise

variable {n k t : ℕ} {v : Fin k → Vec n} {r : Fin t → Vec n}

def hull (v : Fin k → Vec n) (r : Fin t → Vec n) : Set (V n) :=
  convexHull ℝ (Set.range fun i => realVec (v i)) +
    finitely_generated_cone (fun i => realVec (r i))

def Valid (v : Fin k → Vec n) (r : Fin t → Vec n) (a : V n) (b : ℝ) : Prop :=
  (∀ i, a ⬝ᵥ realVec (v i) ≤ b) ∧ ∀ j, a ⬝ᵥ realVec (r j) ≤ 0

lemma convex_valid {a : V n} {b : ℝ} (h : ∀ i, a ⬝ᵥ realVec (v i) ≤ b)
    {x : V n} (hx : x ∈ convexHull ℝ (Set.range fun i => realVec (v i))) :
    a ⬝ᵥ x ≤ b := by
  change x ∈ {z : V n | a ⬝ᵥ z ≤ b}
  refine convexHull_min ?_ ?_ hx
  · rintro _ ⟨i,rfl⟩
    exact h i
  · intro y hy z hz s t hs ht he
    change a ⬝ᵥ (s • y + t • z) ≤ b
    rw [dotProduct_add,dotProduct_smul,dotProduct_smul,smul_eq_mul,smul_eq_mul]
    exact (add_le_add (mul_le_mul_of_nonneg_left hy hs)
      (mul_le_mul_of_nonneg_left hz ht)).trans_eq (by rw [← add_mul,he,one_mul])

lemma member_valid {a : V n} {b : ℝ} (h : Valid v r a b)
    {x : V n} (hx : x ∈ hull v r) : a ⬝ᵥ x ≤ b := by
  obtain ⟨y,hy,z,hz,rfl⟩ := Set.mem_add.mp hx
  obtain ⟨μ,hμ,rfl⟩ := mem_finitely_generated_cone_iff.mp hz
  rw [dotProduct_add,dotProduct_sum]
  refine (add_le_of_nonpos_right ?_).trans (convex_valid h.1 hy)
  refine Finset.sum_nonpos fun i _ => ?_
  rw [dotProduct_smul,smul_eq_mul]
  exact mul_nonpos_of_nonneg_of_nonpos (hμ i) (h.2 i)

/-- This also works when the list of points is empty. In that case
the constant contradiction is one of the tested inequalities. -/
lemma of_all_valid {x : V n} (h : ∀ a b, Valid v r a b → a ⬝ᵥ x ≤ b) :
    x ∈ hull v r := by
  by_cases hk : Nonempty (Fin k)
  · obtain ⟨j⟩ := hk
    have hp : is_polyhedron (hull v r) :=
      is_polyhedron_iff_eq_polytope_add_finitely_generated_cone.mpr
        ⟨_,⟨Set.range (fun i => realVec (v i)),Set.finite_range _,rfl⟩,t,
          (fun i => realVec (r i)),rfl⟩
    obtain ⟨m,A,b,e⟩ := hp
    have hv (i) : realVec (v i) ∈ hull v r := listedVertex_mem_polyhedron v r rfl i
    rw [e]
    intro i
    apply h (A i) (b i)
    constructor
    · intro l
      have hl := hv l
      rw [e] at hl
      exact hl i
    · intro l
      apply Slack.slope (u:=A i ⬝ᵥ realVec (v j)) (w:=b i)
      intro s hs
      have hl := feasibleAddSmulListedRay v r (P:=hull v r) rfl (hv j) l hs
      rw [e] at hl
      rw [← smul_eq_mul,← dotProduct_smul,← dotProduct_add]
      exact hl i
  · have := h 0 (-1) ⟨fun i => (hk ⟨i⟩).elim,fun _ => by simp⟩
    norm_num at this

end Remark725
