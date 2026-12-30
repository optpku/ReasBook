/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap07.section_7_5.ch7_sec7_5_example_7_23.Relaxation

namespace Subtour723.PhaseI
open FixedQuery EncodingSize EllipsoidCut.Grid Homogeneous
open scoped Matrix
variable {n m : ℕ}

/-- This open set is strictly inside all relaxed rows, including all
subtour cuts. Its definition does not require the original LP to be feasible. -/
def core (m : ℕ) : Set (Fin (m+1) → ℝ) :=
  {z | 2 < 3*z 0} ∩ (⋂ i, {z | 0 < z i ∧ z i < 1}) ∩
    {z | ∑ i : Fin m, rest z i < 1}

lemma core_open (m : ℕ) : IsOpen (core m) := by
  apply IsOpen.inter
  · apply IsOpen.inter (isOpen_lt continuous_const (by fun_prop))
    apply isOpen_iInter_of_finite
    intro i
    exact (isOpen_lt continuous_const (continuous_apply i)).inter
      (isOpen_lt (continuous_apply i) continuous_const)
  · exact isOpen_lt (by unfold rest; fun_prop) continuous_const

noncomputable def center (m : ℕ) : Fin (m+1) → ℝ := Fin.cons (3/4) (fun _ => 1/((m:ℝ)+2))

lemma center_mem (m : ℕ) : center m ∈ core m := by
  refine ⟨⟨?_,Set.mem_iInter.mpr (fun i => ?_)⟩,?_⟩
  · change 2 < 3 * center m 0
    norm_num [center]
  · change 0 < center m i ∧ center m i < 1
    cases i using Fin.cases with
    | zero => norm_num [center]
    | succ j =>
      simp only [center,Fin.cons_succ]
      exact ⟨by positivity,(div_lt_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α:=ℝ) m])⟩
  · change ∑ i : Fin m, rest (center m) i < 1
    simp only [rest,center,Fin.cons_succ,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
      nsmul_eq_mul,← mul_div_assoc,mul_one]
    exact (div_lt_one (by positivity)).mpr (by linarith)

lemma core_subset (E : Edges n m) : core m ⊆ body E := by
  rintro z ⟨⟨h,hz⟩,hs⟩
  change 2 < 3 * z 0 at h
  change ∑ i : Fin m, rest z i < 1 at hs
  have hz' (i) : 0 < z i ∧ z i < 1 := Set.mem_iInter.mp hz i
  have aux (a : Mask m) : 0 ≤ total a (rest z) ∧ total a (rest z) < 1 := by
    rw [total_eq]
    constructor
    · apply Finset.sum_nonneg
      intro i _
      split
      · exact (hz' i.succ).1.le
      · exact le_rfl
    · apply lt_of_le_of_lt _ hs
      apply Finset.sum_le_sum
      intro i _
      split
      · exact le_rfl
      · exact (hz' i.succ).1.le
  refine ⟨(local_iff E z).mpr ⟨fun i => ⟨(hz' i).1.le,(hz' i).2.le⟩,?_,?_⟩,?_⟩
  · intro v
    linarith [(aux (inc E v)).1]
  · intro v
    linarith [(aux (inc E v)).2]
  · intro c _
    rw [lower_iff]
    linarith [(aux (cut E c)).1]

theorem full (E : Edges n m) : (interior (body E)).Nonempty :=
  ⟨center m,interior_maximal (core_subset E) (core_open m) (center_mem m)⟩

/-- The following presentation is only used for the coefficient bound.
No code below constructs this finite type at run time. -/
abbrev Index (E : Edges n m) :=
  Fin (localRows E).length ⊕ {c : Side n // Proper (List.finRange n) c}

def constraint (E : Edges n m) : Index E → Row (m+1)
  | .inl i => (localRows E).get i
  | .inr c => lower (cut E c.val)

lemma constraint_short (E : Edges n m) (i : Index E) : short (constraint E i) := by
  cases i with
  | inl j => exact local_short E _ (List.get_mem _ j)
  | inr c => exact lower_short _

lemma constraint_iff (E : Edges n m) (z : Fin (m+1) → ℝ) :
    z ∈ body E ↔ ∀ i, Holds (constraint E i) z := by
  constructor
  · intro h i
    cases i with
    | inl j => exact h.1 _ (List.get_mem _ j)
    | inr c => exact h.2 c.val c.property
  · intro h
    refine ⟨?_,fun c hc => h (.inr ⟨c,hc⟩)⟩
    intro r hr
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hr
    exact h (.inl i)

theorem presentation (E : Edges n m) :
    ∃ k, ∃ A : Matrix (Fin k) (Fin (m+1)) ℚ, ∃ b : Fin k → ℚ,
      body E = rational_matrix_polyhedron A b ∧
      (∀ i j, rational (A i j) ≤ 4) ∧ (∀ i, rational (b i) ≤ 4) := by
  classical
  let f := (Fintype.equivFin (Index E)).symm
  let A : Matrix (Fin (Fintype.card (Index E))) (Fin (m+1)) ℚ :=
    Matrix.of fun j => (constraint E (f j)).1
  let b := fun j => (constraint E (f j)).2
  refine ⟨_,A,b,?_,fun j => (constraint_short E (f j)).1,fun j => (constraint_short E (f j)).2⟩
  ext z
  erw [constraint_iff,mem_rational_matrix_polyhedron,f.surjective.forall]
  rfl

end Subtour723.PhaseI
