/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_FrameBody
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_StrictRounding
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_BodyFamily
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_BodyInterior
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_ScaledSearch

/-! Uniform stopping on bodies in simplex coordinates. Compactness is
used only in the bound. No cover or bound is passed to the program. -/
namespace FlatnessBits.UniformGrid
open RationalGrid RoundingSearch FlatnessGeometry FlatnessSupport
open UnitSimplex FrameBody ScaledBound Polynomial
open scoped Topology
variable {n m : ℕ}

def covered (n k : ℕ) : Set (ConvexBody (Fin n → ℝ)) :=
  {K | ∃ j ≤ k, ∃ p ∈ grid n j, IsUnit p.1.det ∧
    E (innerMatrix p.1) p.2 ⊆ (K : Set (Fin n → ℝ)) ∧
    (K : Set (Fin n → ℝ)) ⊆ E p.1 p.2}

theorem mono (n : ℕ) {k l : ℕ} (h : k ≤ l) : covered n k ⊆ covered n l := by
  rintro K ⟨j,hj,hs⟩
  exact ⟨j,hj.trans h,hs⟩

theorem full {P : Set (Fin n → ℝ)} (h : Normal P) : (interior P).Nonempty :=
  ⟨_,mem_interior_iff_mem_nhds.mpr
    (Filter.mem_of_superset (Metric.closedBall_mem_nhds _ (radius_pos n)) h.1)⟩

theorem cover (d : ℕ) : ∃ k : ℕ, ∀ K : ConvexBody (Fin d → ℝ),
    Normal (K : Set (Fin d → ℝ)) → K ∈ covered d k := by
  let U := fun k ↦ interior (covered d k)
  have hd : Directed (· ⊆ ·) U :=
    fun i j ↦ ⟨max i j,interior_mono (mono d (le_max_left _ _)),
      interior_mono (mono d (le_max_right _ _))⟩
  have hc := BodyFamily.compact (fun _ : Fin d ↦ radius d) (radius d)
  have hall : {K : ConvexBody (Fin d → ℝ) | Normal (K : Set (Fin d → ℝ))} ⊆ ⋃ k, U k := by
    intro K hK
    obtain ⟨C,q,hC,hi,ho⟩ := StrictRounding.exists_data K (full hK)
    obtain ⟨k,hk⟩ := (grid_mem C q).exists
    refine Set.mem_iUnion.mpr ⟨k,mem_interior_iff_mem_nhds.mpr ?_⟩
    have hs := BodyInterior.stable (compact_E (innerMatrix_nonsingular hC)) isOpen_interior K hi ho
    exact Filter.mem_of_superset hs fun L hL ↦
      ⟨k,le_rfl,(C,q),hk,hC,hL.1,hL.2.trans interior_subset⟩
  obtain ⟨k,hk⟩ := hc.elim_directed_cover U (fun _ ↦ isOpen_interior) hall hd
  exact ⟨k,fun K hK ↦ interior_subset (hk (show Normal (K : Set (Fin d → ℝ)) from hK))⟩

theorem compact (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)
    (h : Normal (rational_matrix_polyhedron A b)) : IsCompact (rational_matrix_polyhedron A b) :=
  (isCompact_closedBall _ _).of_isClosed_subset (isClosed_polyhedron_le_set_local _ _) h.2

theorem levels (d : ℕ) : ∃ k : ℕ, ∀ {r : ℕ} (U : Matrix (Fin r) (Fin d) ℚ) (v : Fin r → ℚ)
    (h : Normal (rational_matrix_polyhedron U v)),
    level U v (full h) (compact U v h) ≤ k := by
  obtain ⟨k,hk⟩ := cover d
  refine ⟨k,?_⟩
  intro r U v h
  let K := rationalMatrixPolyhedronConvexBody U v (full h) (compact U v h)
  obtain ⟨j,hj,p,hp,hC,hi,ho⟩ := hk K h
  refine le_trans ?_ hj
  apply Nat.find_min'
  exact (trial_some_iff U v j).mpr ⟨p,hp,(ExactRounding.check_iff U v _ _).mpr ⟨hC,hi,ho⟩⟩

theorem count (d : ℕ) : ∃ c : ℕ, ∀ {r : ℕ} (U : Matrix (Fin r) (Fin d) ℚ) (v : Fin r → ℚ)
    (h : Normal (rational_matrix_polyhedron U v)),
    attempts U v (full h) (compact U v h) ≤ c := by
  obtain ⟨k,hk⟩ := levels d
  refine ⟨∑ j ∈ Finset.range (k+1), (grid d j).length,?_⟩
  intro r U v h
  rw [← examined]
  exact (Finset.sum_le_sum fun j _ ↦ (RoundingLoop.scan_spec U v (grid d j)).2.1).trans
    (Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.succ_le_succ (hk U v h))))

theorem polynomial (d : ℕ) : ∃ p : Polynomial ℕ, ∀ {r : ℕ}
    (U : Matrix (Fin r) (Fin d) ℚ) (v : Fin r → ℚ)
    (_h : Normal (rational_matrix_polyhedron U v)),
    (ScaledSearch.run U v).2 ≤ p.eval (system U v).length := by
  obtain ⟨c,hc⟩ := count d
  obtain ⟨p,hp⟩ := WordDomain.polynomial d
  obtain ⟨q,hq⟩ := ScaledBound.polynomial d
  refine ⟨p + C c * q.comp (X + C c.size),?_⟩
  intro r U v h
  rw [ScaledSearch.success U v (full h) (compact U v h)]
  simp only [eval_add, eval_mul, eval_C, eval_comp, eval_X]
  exact Nat.add_le_add (hp U v) ((hq U v _ _).trans
    (Nat.mul_le_mul (hc U v h) (evalMono _ (Nat.add_le_add_left (Nat.size_le_size (hc U v h)) _))))

end FlatnessBits.UniformGrid
