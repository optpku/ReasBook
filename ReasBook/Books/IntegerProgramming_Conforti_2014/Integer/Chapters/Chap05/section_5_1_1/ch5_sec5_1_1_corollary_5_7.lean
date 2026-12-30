/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap05.section_5_1.ch5_sec5_1_remark_5_1
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap05.section_5_1_1.ch5_sec5_1_1_corollary_5_7.BasisFamily
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap05.section_5_1_1.ch5_sec5_1_1_theorem_5_5

open scoped Matrix SplitHullNotation
open scoped SplitBasisNotation

section Corollary57

variable {m n : ℕ}

/-!
The reusable restricted-row polyhedron and split-basis family API for Corollary 5.7 lives in the
item-local foundation module imported above. This file remains the source-facing labeled theorem.
-/

/-- Helper for ch5_sec5_1_1_corollary_5_7: the pure split attached to the nonzero coefficient
vector `π` uses all coordinates as integer coordinates, so the continuous-side vanishing condition
is vacuous. -/
lemma pureSplit_zeroOnContinuous
    (π : {π : Fin n → ℤ // π ≠ 0})
    (_π0 : ℤ) :
    ∀ j ∈ (Finset.univ : Finset (Fin n))ᶜ, π.1 j = 0 := by
  -- The complement of `Finset.univ` is empty, so there are no coordinates to check.
  intro j hj
  simp at hj

/-- Helper for ch5_sec5_1_1_corollary_5_7: package a nonzero pure split vector as a Chapter 5
`Split` over all coordinates. -/
def pureSplit
    (π : {π : Fin n → ℤ // π ≠ 0})
    (π0 : ℤ) :
    Split (Finset.univ : Finset (Fin n)) where
  π := π.1
  π0 := π0
  nonzero := π.2
  zero_on_continuous := pureSplit_zeroOnContinuous π π0

/-- Helper for ch5_sec5_1_1_corollary_5_7: after reindexing the restricted-row system `P_B`
along `Finset.equivFin B`, it is a standard matrix polyhedron. -/
lemma P_B_is_polyhedron
    (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ)
    (B : Finset (Fin m)) :
    is_polyhedron (P_B A b B) := by
  -- Reindex the restricted rows to `Fin B.card` so the result matches `polyhedron_le_set`.
  refine ⟨B.card, (basis_row_matrix A B).reindex (Finset.equivFin B) (Equiv.refl _),
    basis_row_rhs b B ∘ (Finset.equivFin B).symm, ?_⟩
  ext x
  constructor
  · intro hx
    change
      (basis_row_matrix A B).reindex (Finset.equivFin B) (Equiv.refl _) *ᵥ x ≤
        basis_row_rhs b B ∘ (Finset.equivFin B).symm
    intro k
    exact (mem_P_B_rows_iff A b B x).mp hx ((Finset.equivFin B).symm k).1
      ((Finset.equivFin B).symm k).2
  · intro hx
    rw [mem_P_B_rows_iff]
    intro i hi
    have hk := hx ((Finset.equivFin B) ⟨i, hi⟩)
    simpa [basis_row_matrix, basis_row_rhs, Matrix.reindex_apply, Matrix.mulVec, dotProduct]
      using hk

/-- Helper for ch5_sec5_1_1_corollary_5_7: split hulls are monotone with respect to the ambient
set. -/
lemma splitHull_mono
    {P Q : Set (Fin n → ℝ)}
    {π : Fin n → ℤ}
    {π0 : ℤ}
    (hPQ : P ⊆ Q) :
    P^(π, π0) ⊆ Q^(π, π0) := by
  -- Lift branch membership through `hPQ`, then apply `convexHull_mono`.
  rw [split_hull, split_hull]
  refine convexHull_mono ?_
  intro x hx
  rcases hx with hx | hx
  · left
    exact (mem_split_branch_lower_iff).2
      ⟨hPQ (mem_split_branch_lower_iff.mp hx).1, (mem_split_branch_lower_iff.mp hx).2⟩
  · right
    exact (mem_split_branch_upper_iff).2
      ⟨hPQ (mem_split_branch_upper_iff.mp hx).1, (mem_split_branch_upper_iff.mp hx).2⟩

/-- Helper for ch5_sec5_1_1_corollary_5_7: every split hull of a polyhedron is contained in the
ambient polyhedron. This is the local specialization of Proposition 5.2 needed for `P_B`. -/
lemma splitHull_subset_of_polyhedron
    (P : Set (Fin n → ℝ))
    (hP : is_polyhedron P)
    (π : Fin n → ℤ)
    (π0 : ℤ) :
    P^(π, π0) ⊆ P := by
  have hP_convex : Convex ℝ P := convex_of_is_polyhedron hP
  rw [split_hull]
  refine convexHull_min ?_ hP_convex
  intro x hx
  rcases hx with hx | hx
  · exact (mem_split_branch_lower_iff.mp hx).1
  · exact (mem_split_branch_upper_iff.mp hx).1

/-- Helper for ch5_sec5_1_1_corollary_5_7: every ambient feasible point stays feasible after
restricting the row system to `B`. -/
lemma polyhedron_subset_P_B
    (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ)
    (B : Finset (Fin m)) :
    polyhedron_le_set A b ⊆ P_B A b B := by
  -- A point satisfying every row inequality certainly satisfies the subfamily indexed by `B`.
  intro x hx
  rw [mem_P_B_rows_iff]
  intro i _hi
  exact hx i

/-- Helper for ch5_sec5_1_1_corollary_5_7: a singleton row set belongs to `𝓑[A]` exactly when
its unique row is nonzero. -/
lemma singleton_mem_𝓑_of_row_ne_zero
    (A : Matrix (Fin m) (Fin n) ℝ)
    {i : Fin m}
    (hi : A i ≠ 0) :
    ({i} : Finset (Fin m)) ∈ 𝓑[A] := by
  -- A singleton family is linearly independent as soon as its only vector is nonzero.
  rw [mem_𝓑_split_iff]
  refine (linearIndependent_subsingleton_index_iff (R := ℝ)
    (f := fun j : {j // j ∈ ({i} : Finset (Fin m))} ↦ A j.1)).2 ?_
  intro j
  have hj : j.1 = i := Finset.mem_singleton.mp j.2
  simpa [hj] using hi

/-- Helper for ch5_sec5_1_1_corollary_5_7: if `x` lies in every basis-indexed split hull, then
the singleton-basis rows force `x` back into the ambient polyhedron. -/
lemma memPolyhedron_of_memAllBasisSplitHulls
    (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ)
    (hP : (polyhedron_le_set A b).Nonempty)
    (π : Fin n → ℤ)
    (π0 : ℤ)
    {x : Fin n → ℝ}
    (hx :
      ∀ B : Finset (Fin m), B ∈ 𝓑[A] → x ∈ (P_B A b B)^(π, π0)) :
    x ∈ polyhedron_le_set A b := by
  -- Check the ambient row inequalities one row at a time.
  intro i
  by_cases hi : A i = 0
  · rcases hP with ⟨y, hy⟩
    have hyi : 0 ≤ b i := by
      simpa [Matrix.mulVec, dotProduct, hi] using hy i
    simpa [Matrix.mulVec, dotProduct, hi] using hyi
  · have hB : ({i} : Finset (Fin m)) ∈ 𝓑[A] := singleton_mem_𝓑_of_row_ne_zero A hi
    have hxB := hx {i} hB
    have hxPB :
        x ∈ P_B A b ({i} : Finset (Fin m)) := by
      -- Strip the split hull down to the underlying singleton-row polyhedron.
      exact splitHull_subset_of_polyhedron (P_B A b ({i} : Finset (Fin m)))
        (P_B_is_polyhedron A b ({i} : Finset (Fin m))) π π0 hxB
    have hrow := (mem_P_B_rows_iff A b ({i} : Finset (Fin m)) x).mp hxPB i (by simp)
    simpa using hrow

/-- Helper for ch5_sec5_1_1_corollary_5_7: the support of a basic row multiplier is a basis row
set and the multiplier is supported there in the explicit `P_B` sense. -/
lemma supportBasisData_of_basicRowMultiplier
    (A : Matrix (Fin m) (Fin n) ℝ)
    (π : {π : Fin n → ℤ // π ≠ 0})
    (u : Fin m → ℝ)
    (huBasic : u ∈ basic_row_multiplier_set A π.1) :
    row_multiplier_support u ∈ 𝓑[A] ∧
      IsSupportedSplitRowMultiplier A π.1 (row_multiplier_support u) u := by
  rcases (mem_basic_row_multiplier_set_iff A π.1 u).mp huBasic with ⟨huRow, huIndep⟩
  refine ⟨?_, ?_⟩
  · -- The basic multiplier hypothesis already records linear independence on the support rows.
    simpa [RowMultiplierHasIndependentSupportRows] using huIndep
  · -- Unfold the support package into the row equation and vanishing-off-support statement.
    refine (isSupportedSplitRowMultiplier_iff A π.1 (row_multiplier_support u) u).2 ?_
    refine ⟨huRow, ?_⟩
    intro i hi
    by_contra hu_ne_zero
    exact hi ((mem_row_multiplier_support_iff u i).2 hu_ne_zero)

/-- Helper for ch5_sec5_1_1_corollary_5_7: reindexing the actual support of `u` preserves a
weighted dot product whenever the coefficient vector vanishes off that support. -/
lemma reindexedSupportDot_eq
    (u w g : Fin m → ℝ)
    (hw_zero : ∀ i : Fin m, i ∉ row_multiplier_support u → w i = 0) :
    let B : Finset (Fin m) := row_multiplier_support u
    let e : {i // i ∈ B} ≃ Fin B.card := Finset.equivFin B
    (fun k : Fin B.card ↦ w (e.symm k).1) ⬝ᵥ
        (fun k : Fin B.card ↦ g (e.symm k).1) =
      w ⬝ᵥ g := by
  -- First undo the `Finset.equivFin` reindexing, then restore the dropped zero coordinates.
  dsimp
  change
    Finset.sum Finset.univ
      (fun k : Fin (row_multiplier_support u).card ↦
        w ((Finset.equivFin (row_multiplier_support u)).symm k).1 *
          g ((Finset.equivFin (row_multiplier_support u)).symm k).1) =
      Finset.sum Finset.univ (fun i : Fin m ↦ w i * g i)
  calc
    _ = Finset.sum (row_multiplier_support u).attach (fun i ↦ w i.1 * g i.1) := by
          simpa using (Finset.equivFin (row_multiplier_support u)).symm.sum_comp
            (fun i : {i // i ∈ row_multiplier_support u} ↦ w i.1 * g i.1)
    _ = Finset.sum (row_multiplier_support u) (fun i : Fin m ↦ w i * g i) := by
          simpa using
            Finset.sum_attach (row_multiplier_support u) (fun i : Fin m ↦ w i * g i)
    _ = Finset.sum Finset.univ (fun i : Fin m ↦ if u i ≠ 0 then w i * g i else 0) := by
          rw [row_multiplier_support, Finset.sum_filter]
    _ = Finset.sum Finset.univ (fun i : Fin m ↦ w i * g i) := by
          refine Finset.sum_congr rfl ?_
          intro i _hi
          by_cases hiu : u i ≠ 0
          · simp [hiu]
          · have hi_support : i ∉ row_multiplier_support u := by
              simp [row_multiplier_support, hiu]
            simp [hiu, hw_zero i hi_support]
    _ = Finset.sum Finset.univ (fun i : Fin m ↦ w i * g i) := by
          rfl

/-- One fixed split is determined by the ambient constraints and restrictions
to independent row sets. This step needs no feasible reference point. -/
lemma memSplitHull_of_independent_restrictions
    (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (π : {π : Fin n → ℤ // π ≠ 0}) (π0 : ℤ) {x : Fin n → ℝ}
    (hxPoly : x ∈ polyhedron_le_set A b)
    (hxAll : ∀ B ∈ 𝓑[A], x ∈ (P_B A b B)^(π.1, π0)) :
    x ∈ (polyhedron_le_set A b)^(π.1, π0) := by
  -- Route correction: prove the ambient cut inequality by transporting the fixed split to the
  -- support-restricted system of the chosen basic multiplier and applying Theorem 5.5 there.
  let s := pureSplit π π0
  have hxSplit : x ∈ split_polyhedron A b s := by
    rw [split_polyhedron_eq_basic_split_cut_system A b s]
    refine (mem_basic_split_cut_system_iff A b s s.π0 x).2 ?_
    refine ⟨hxPoly, ?_⟩
    intro u huBasic hub_left hub_right
    let B : Finset (Fin m) := row_multiplier_support u
    have hBasisData := supportBasisData_of_basicRowMultiplier A π u huBasic
    have hB : B ∈ 𝓑[A] := by
      simpa [B] using hBasisData.1
    let e : {i // i ∈ B} ≃ Fin B.card := Finset.equivFin B
    let A_B : Matrix (Fin B.card) (Fin n) ℝ :=
      (basis_row_matrix A B).reindex e (Equiv.refl _)
    let b_B : Fin B.card → ℝ := basis_row_rhs b B ∘ e.symm
    let u_B : Fin B.card → ℝ := fun k ↦ u (e.symm k).1
    have hPB_eq : P_B A b B = polyhedron_le_set A_B b_B := by
      -- Reindex the restricted rows to `Fin B.card` once so the Chapter 5 matrix API applies.
      ext y
      constructor
      · intro hy k
        exact (mem_P_B_rows_iff A b B y).mp hy ((e.symm k).1) ((e.symm k).2)
      · intro hy
        rw [mem_P_B_rows_iff]
        intro i hi
        have hk := hy (e ⟨i, hi⟩)
        simpa [A_B, b_B, e, basis_row_matrix, basis_row_rhs, Matrix.reindex_apply,
          Matrix.mulVec, dotProduct] using hk
    have hxRestricted :
        x ∈ split_polyhedron A_B b_B s := by
      refine (mem_split_polyhedron_iff).2 ?_
      simpa [s, pureSplit, hPB_eq] using hxAll B hB
    have huB_basic :
        u_B ∈ basic_row_multiplier_set A_B s := by
      -- The support-restricted multiplier keeps the same split row and now has full support.
      refine (mem_basic_row_multiplier_set_iff A_B s u_B).2 ?_
      constructor
      · -- The left multiplication is just the ambient row equation summed over the true support.
        ext j
        have huRow : u ᵥ* A = fun j : Fin n ↦ (π.1 j : ℝ) := hBasisData.2.1
        have huB_row :
            (u_B ᵥ* A_B) j = (u ᵥ* A) j := by
          simpa [u_B, A_B, e, basis_row_matrix, dotProduct, Matrix.reindex_apply] using
            reindexedSupportDot_eq u u (fun i : Fin m ↦ A i j) (fun i hi ↦ hBasisData.2.2 i hi)
        exact huB_row.trans (congrFun huRow j)
      · have hRows :
            LinearIndependent ℝ (fun i : {i // i ∈ B} ↦ basis_row_matrix A B i) := by
          simpa [basis_row_matrix] using (mem_𝓑_split_iff A B).mp hB
        have hRows_reindexed :
            LinearIndependent ℝ (fun k : Fin B.card ↦ A_B k) := by
          simpa [A_B, e, Matrix.reindex_apply] using hRows.comp e.symm e.symm.injective
        have huB_nonzero : ∀ k : Fin B.card, u_B k ≠ 0 := by
          intro k
          simpa [u_B] using (mem_row_multiplier_support_iff u ((e.symm k).1)).1 ((e.symm k).2)
        have huB_support :
            row_multiplier_support u_B = Finset.univ := by
          ext k
          simp [row_multiplier_support, u_B, huB_nonzero k]
        rw [RowMultiplierHasIndependentSupportRows, huB_support]
        exact hRows_reindexed.comp (fun i : {k // k ∈ (Finset.univ : Finset (Fin B.card))} ↦ i.1)
          (fun _ _ h => Subtype.ext h)
    have huB_dot :
        u_B ⬝ᵥ b_B = u ⬝ᵥ b := by
      -- The restricted right-hand side is just the ambient one summed over the support of `u`.
      change
        (fun k : Fin B.card ↦ u (e.symm k).1) ⬝ᵥ (fun k : Fin B.card ↦ b (e.symm k).1) =
          u ⬝ᵥ b
      simpa [B, e] using
        reindexedSupportDot_eq u u b (fun i hi ↦ hBasisData.2.2 i (by simpa [B] using hi))
    have hcutRestricted :
        split_cut_value A_B b_B u_B s.π0 x =
          split_cut_value A b u s.π0 x := by
      -- Both normalized slack terms are unchanged by restricting to the actual support of `u`.
      have hslack :
          b_B - A_B *ᵥ x = fun k : Fin B.card ↦ (b - A *ᵥ x) ((e.symm k).1) := by
        funext k
        simp [b_B, A_B, e, basis_row_rhs, basis_row_matrix, Matrix.reindex_apply,
          Matrix.mulVec, dotProduct]
      have hpos_zero :
          ∀ i : Fin m, i ∉ row_multiplier_support u → row_multiplier_pos u i = 0 := by
        intro i hi
        have hui : u i = 0 := hBasisData.2.2 i hi
        simp [row_multiplier_pos, hui]
      have hneg_zero :
          ∀ i : Fin m, i ∉ row_multiplier_support u → row_multiplier_neg u i = 0 := by
        intro i hi
        have hui : u i = 0 := hBasisData.2.2 i hi
        simp [row_multiplier_neg, hui]
      have hpos_dot :
          row_multiplier_pos u_B ⬝ᵥ (b_B - A_B *ᵥ x) =
            row_multiplier_pos u ⬝ᵥ (b - A *ᵥ x) := by
        rw [hslack]
        simpa [u_B, e, row_multiplier_pos] using
          reindexedSupportDot_eq u (row_multiplier_pos u) (b - A *ᵥ x) hpos_zero
      have hneg_dot :
          row_multiplier_neg u_B ⬝ᵥ (b_B - A_B *ᵥ x) =
            row_multiplier_neg u ⬝ᵥ (b - A *ᵥ x) := by
        rw [hslack]
        simpa [u_B, e, row_multiplier_neg] using
          reindexedSupportDot_eq u (row_multiplier_neg u) (b - A *ᵥ x) hneg_zero
      simp [split_cut_value, hpos_dot, hneg_dot, huB_dot]
    have hcutB :
        1 ≤ split_cut_value A_B b_B u_B s.π0 x := by
      have hub_left_B : (s.π0 : ℝ) < u_B ⬝ᵥ b_B := by
        simpa [s, pureSplit, huB_dot] using hub_left
      have hub_right_B : u_B ⬝ᵥ b_B < (s.π0 : ℝ) + 1 := by
        simpa [s, pureSplit, huB_dot] using hub_right
      exact validSplitCutValue_of_memSplitPolyhedron
        A_B b_B s hxRestricted u_B huB_basic hub_left_B hub_right_B
    have hcutAmbient : 1 ≤ split_cut_value A b u π0 x := by
      calc
        1 ≤ split_cut_value A_B b_B u_B s.π0 x := hcutB
        _ = split_cut_value A b u π0 x := by
            simpa [s, pureSplit] using hcutRestricted
    exact hcutAmbient
  have hxSplit' : x ∈ (polyhedron_le_set A b)^(s, s.π0) :=
    (mem_split_polyhedron_iff).1 hxSplit
  simpa [s, pureSplit] using hxSplit'

/-- Corollary 5.7. If `P = {x ∈ ℝ^n | A x ≤ b}` is nonempty, then its split closure is the
intersection of the split closures of the restricted polyhedra `P_B` over all
`B ∈ 𝓑[A]`. -/
theorem split_polyhedron_eq_iInter_P_B
    (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ)
    (hP : (polyhedron_le_set A b).Nonempty) :
    (polyhedron_le_set A b)^split =
      ⋂ B ∈ 𝓑[A], (P_B A b B)^split := by
  ext x
  constructor
  · intro hx
    have hxSplit :
        ∀ B : Finset (Fin m), B ∈ 𝓑[A] → x ∈ (P_B A b B)^split := by
      intro B hB
      rw [mem_split_closure_iff]
      intro π π0
      -- The easy inclusion uses only `polyhedron_le_set A b ⊆ P_B A b B`.
      exact splitHull_mono (polyhedron_subset_P_B A b B)
        ((mem_split_closure_iff (polyhedron_le_set A b) x).mp hx π π0)
    simpa [Set.mem_iInter] using hxSplit
  · intro hx
    rw [mem_split_closure_iff]
    intro π π0
    have hxInter :
        ∀ B : Finset (Fin m), B ∈ 𝓑[A] → x ∈ (P_B A b B)^split := by
      simpa [Set.mem_iInter] using hx
    have hxAll :
        ∀ B : Finset (Fin m), B ∈ 𝓑[A] → x ∈ (P_B A b B)^(π.1, π0) := by
      intro B hB
      have hxB : x ∈ (P_B A b B)^split := hxInter B hB
      exact (mem_split_closure_iff (P_B A b B) x).mp hxB π π0
    have hxPoly : x ∈ polyhedron_le_set A b :=
      memPolyhedron_of_memAllBasisSplitHulls A b hP π.1 π0 hxAll
    exact memSplitHull_of_independent_restrictions A b π π0 hxPoly hxAll

end Corollary57

namespace Corollary57
variable {m n : ℕ}

/-- The family on p. 201 consists of full row bases, not all independent supports. -/
def bases (A : Matrix (Fin m) (Fin n) ℝ) : Set (Finset (Fin m)) :=
  {B | B ∈ 𝓑[A] ∧ B.card = A.rank}

theorem extend (A : Matrix (Fin m) (Fin n) ℝ) (J : Finset (Fin m)) (hj : J ∈ 𝓑[A]) :
    ∃ B ∈ bases A, J ⊆ B := by
  classical
  have li : LinearIndepOn ℝ A.row (J : Set (Fin m)) := hj
  obtain ⟨T,_,sub,span,ind⟩ := exists_linearIndepOn_extension li (Set.subset_univ _)
  let B := T.toFinset
  have e : (B : Set (Fin m)) = T := Set.coe_toFinset T
  have hi : LinearIndepOn ℝ A.row (B : Set (Fin m)) := e.symm ▸ ind
  refine ⟨B,⟨hi,?_⟩,?_⟩
  · have he : Submodule.span ℝ (Set.range A.row) =
        Submodule.span ℝ (Set.range (fun i : {i // i ∈ B} => A.row i.1)) := by
      have eq : Set.range (fun i : {i // i ∈ B} => A.row i.1) = A.row '' T := by
        rw [← e]
        ext x
        simp [Set.mem_image]
      rw [eq]
      apply le_antisymm
      · exact Submodule.span_le.mpr (by simpa using span)
      exact Submodule.span_mono (Set.image_subset_range _ _)
    have ind' : LinearIndependent ℝ (fun i : {i // i ∈ B} => A.row i.1) := hi
    rw [Matrix.rank_eq_finrank_span_row,he,finrank_span_eq_card ind',Fintype.card_coe]
  intro i hi
  exact Set.mem_toFinset.mpr (sub hi)

theorem bases_nonempty (A : Matrix (Fin m) (Fin n) ℝ) : (bases A).Nonempty := by
  have h : (∅ : Finset (Fin m)) ∈ 𝓑[A] := by
    rw [mem_𝓑_split_iff]
    exact linearIndependent_empty_type
  obtain ⟨B,hb,_⟩ := extend A ∅ h
  exact ⟨B,hb⟩

/-- Keep the ambient set as in splitClosure, in particular when no
nonzero split is supported on the integer block. -/
def closureOn (I : Finset (Fin n)) (P : Set (Fin n → ℝ)) :=
  P ∩ ⋂ s : Split I, split_hull P s s.π0

def basisIntersection (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (I : Finset (Fin n)) :=
  ⋂ B ∈ bases A, closureOn I (P_B A b B)

lemma restrictions {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ}
    {I : Finset (Fin n)} {x : Fin n → ℝ} (hx : x ∈ basisIntersection A b I)
    (J : Finset (Fin m)) (hj : J ∈ 𝓑[A]) : x ∈ closureOn I (P_B A b J) := by
  obtain ⟨B,hB,sub⟩ := extend A J hj
  have hb := Set.mem_iInter.mp (Set.mem_iInter.mp hx B) hB
  have le : P_B A b B ⊆ P_B A b J := fun y hy =>
    (mem_P_B_rows_iff _ _ _ y).mpr fun i hi => (mem_P_B_rows_iff _ _ _ y).mp hy i (sub hi)
  exact ⟨le hb.1,Set.mem_iInter.mpr fun s => splitHull_mono le (Set.mem_iInter.mp hb.2 s)⟩

theorem guarded (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (I : Finset (Fin n)) :
    splitClosure A b I = polyhedron_le_set A b ∩ basisIntersection A b I := by
  ext x
  rw [mem_splitClosure_iff]
  constructor
  · rintro ⟨hp,hs⟩
    refine ⟨hp,Set.mem_iInter.mpr fun B => Set.mem_iInter.mpr fun _ => ?_⟩
    have sub := polyhedron_subset_P_B A b B
    exact ⟨sub hp,Set.mem_iInter.mpr fun s => splitHull_mono sub (hs s)⟩
  rintro ⟨hp,hr⟩
  refine ⟨hp,fun s => ?_⟩
  exact memSplitHull_of_independent_restrictions A b ⟨s.π,s.nonzero⟩ s.π0 hp
    (fun J hj => Set.mem_iInter.mp (restrictions hr J hj).2 s)

def zeroRowsOK (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) :=
  ∀ i, A i = 0 → 0 ≤ b i

/-- When P is empty, the only constraints lost in taking all full bases
are impossible rows of the form 0 ≤ bᵢ with bᵢ negative. -/
theorem exact_formula (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (I : Finset (Fin n)) [Decidable (zeroRowsOK A b)] :
    splitClosure A b I = if zeroRowsOK A b then basisIntersection A b I else ∅ := by
  rw [guarded]
  split
  · rename_i good
    apply Set.inter_eq_right.mpr
    intro x hx i
    by_cases z : A i = 0
    · simpa [Matrix.mulVec,z] using good i z
    exact (mem_P_B_rows_iff A b {i} x).mp
      (restrictions hx {i} (singleton_mem_𝓑_of_row_ne_zero A z)).1 i (by simp)
  rename_i bad
  apply Set.eq_empty_of_forall_notMem
  intro x hx
  apply bad
  intro i z
  simpa [Matrix.mulVec,z] using hx.1 i

theorem printed_iff (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (I : Finset (Fin n)) :
    splitClosure A b I = basisIntersection A b I ↔
      zeroRowsOK A b ∨ basisIntersection A b I = ∅ := by
  classical
  rw [exact_formula]
  split
  · simp [*]
  simp [*,eq_comm]

theorem nonempty (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (I : Finset (Fin n))
    (h : (polyhedron_le_set A b).Nonempty) :
    splitClosure A b I = basisIntersection A b I := by
  obtain ⟨x,hx⟩ := h
  apply (printed_iff A b I).mpr
  exact Or.inl fun i hi => by simpa [Matrix.mulVec,hi] using hx i
end Corollary57

namespace Corollary57
variable {m n : ℕ}

/-- Section 5.1 permits the zero split vector. On a convex set it contributes
exactly the ambient constraint retained by closureOn. -/
theorem with_zero_direction (I : Finset (Fin n)) (P : Set (Fin n → ℝ)) (cv : Convex ℝ P) :
    closureOn I P =
    ⋂ π : {v : Fin n → ℤ // ∀ j ∈ Iᶜ, v j = 0}, ⋂ z : ℤ, split_hull P π.val z := by
  have zero (z : ℤ) : split_hull P 0 z = P :=
    (zero_split_hull_eq_convexHull P z).trans cv.convexHull_eq
  ext x
  constructor
  · intro h
    refine Set.mem_iInter.mpr fun π => Set.mem_iInter.mpr fun z => ?_
    by_cases e : π.val = 0
    · rw [e,zero]; exact h.1
    exact Set.mem_iInter.mp h.2 ⟨π.val,z,e,π.2⟩
  intro h
  refine ⟨?_,Set.mem_iInter.mpr fun s =>
    Set.mem_iInter.mp (Set.mem_iInter.mp h ⟨s.π,s.zero_on_continuous⟩) s.π0⟩
  rw [← zero 0]
  exact Set.mem_iInter.mp (Set.mem_iInter.mp h ⟨0,fun _ _ => rfl⟩) 0

theorem no_integer_indices (P : Set (Fin n → ℝ)) : closureOn ∅ P = P := by
  apply Set.inter_eq_left.mpr
  intro x _
  refine Set.mem_iInter.mpr fun s => ?_
  exact (s.nonzero (funext fun j => s.zero_on_continuous j (by simp))).elim

theorem unrestricted (I : Finset (Fin n)) : closureOn I Set.univ = Set.univ := by
  let A : Matrix (Fin 0) (Fin n) ℝ := 0
  let b : Fin 0 → ℝ := 0
  have e : polyhedron_le_set A b = Set.univ :=
    Set.eq_univ_of_forall fun _ i => Fin.elim0 i
  rw [← e]
  change splitClosure A b I = _
  rw [e]
  apply Set.eq_univ_of_forall
  intro x
  rw [mem_splitClosure_iff]
  refine ⟨e.symm ▸ Set.mem_univ x,fun s => ?_⟩
  rw [split_polyhedron_eq_basic_split_cut_system]
  refine (mem_basic_split_cut_system_iff _ _ _ _ x).mpr ⟨fun i => Fin.elim0 i,?_⟩
  intro u hu
  exfalso
  apply s.nonzero
  ext i
  have eq := congrFun hu.1 i
  have he : (s.π i : ℝ) = 0 := by simpa [A] using eq.symm
  exact_mod_cast he

theorem no_rows (A : Matrix (Fin 0) (Fin n) ℝ) (b : Fin 0 → ℝ) (I : Finset (Fin n)) :
    splitClosure A b I = Set.univ ∧ basisIntersection A b I = Set.univ := by
  have e : polyhedron_le_set A b = Set.univ :=
    Set.eq_univ_of_forall fun _ i => Fin.elim0 i
  have l : splitClosure A b I = Set.univ := by
    change closureOn I (polyhedron_le_set A b) = _
    rw [e,unrestricted]
  exact ⟨l,(nonempty A b I ⟨0,by rw [e]; trivial⟩).symm.trans l⟩

theorem zero_matrix (b : Fin m → ℝ) (I : Finset (Fin n)) :
    basisIntersection (0 : Matrix (Fin m) (Fin n) ℝ) b I = Set.univ := by
  apply Set.eq_univ_of_forall
  intro x
  refine Set.mem_iInter.mpr fun B => Set.mem_iInter.mpr fun hb => ?_
  have e : P_B (0 : Matrix (Fin m) (Fin n) ℝ) b B = Set.univ := by
    apply Set.eq_univ_of_forall
    intro y
    rw [mem_P_B_rows_iff]
    intro i hi
    exact (((mem_𝓑_split_iff _ _).mp hb.1).ne_zero ⟨i,hi⟩ rfl).elim
  rw [e,unrestricted]
  trivial

theorem zero_columns (A : Matrix (Fin m) (Fin 0) ℝ) (b : Fin m → ℝ) (I : Finset (Fin 0)) :
    splitClosure A b I = polyhedron_le_set A b ∧ basisIntersection A b I = Set.univ ∧
    (splitClosure A b I = basisIntersection A b I ↔ ∀ i, 0 ≤ b i) := by
  have h : A = 0 := by ext i j; exact Fin.elim0 j
  subst A
  have e := zero_matrix b I
  refine ⟨by rw [guarded,e,Set.inter_univ],e,?_⟩
  rw [printed_iff,e]
  constructor
  · rintro (h | h)
    · exact fun i => h i rfl
    exact (Set.univ_nonempty.ne_empty h).elim
  exact fun h => Or.inl fun i _ => h i

theorem pure_zero_columns (P : Set (Fin 0 → ℝ)) : split_closure P = Set.univ := by
  apply Set.eq_univ_of_forall
  intro x
  rw [mem_split_closure_iff]
  intro π
  exact (π.2 (Subsingleton.elim _ _)).elim

theorem pure_positive (hn : 0 < n) (P : Set (Fin n → ℝ)) (hP : is_polyhedron P) :
    split_closure P = closureOn Finset.univ P := by
  ext x
  rw [mem_split_closure_iff]
  constructor
  · intro h
    let j : Fin n := ⟨0,hn⟩
    have nz : (Pi.single j 1 : Fin n → ℤ) ≠ 0 := by
      intro eq; have := congrFun eq j; simp at this
    exact ⟨splitHull_subset_of_polyhedron P hP _ _ (h ⟨_,nz⟩ 0),
      Set.mem_iInter.mpr fun s => h ⟨s.π,s.nonzero⟩ s.π0⟩
  exact fun h π z => Set.mem_iInter.mp h.2 (pureSplit π z)

/-- In zero columns, both pure intersections are unguarded empty
intersections. In positive dimension the same obstruction as above remains. -/
theorem pure_iff (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) :
    (split_closure (polyhedron_le_set A b) = ⋂ B ∈ bases A, split_closure (P_B A b B)) ↔
      n = 0 ∨ zeroRowsOK A b ∨ basisIntersection A b Finset.univ = ∅ := by
  by_cases hn : n = 0
  · subst n
    simp [pure_zero_columns]
  rw [or_iff_right hn,← printed_iff]
  have eq (B) := pure_positive (Nat.pos_of_ne_zero hn) _ (P_B_is_polyhedron A b B)
  simp only [eq,pure_positive (Nat.pos_of_ne_zero hn) (polyhedron_le_set A b) ⟨m,A,b,rfl⟩]
  rfl

/-- One impossible zero row: the unique basis is empty, hence misses the contradiction. -/
theorem zero_row_counterexample :
    let A : Matrix (Fin 1) (Fin 1) ℝ := 0
    let b : Fin 1 → ℝ := fun _ => -1
    splitClosure A b Finset.univ = ∅ ∧ basisIntersection A b Finset.univ = Set.univ ∧
    split_closure (polyhedron_le_set A b) ≠ ⋂ B ∈ bases A, split_closure (P_B A b B) := by
  classical
  intro A b
  have bad : ¬ zeroRowsOK A b := fun h => by have := h 0 rfl; norm_num [b] at this
  have rhs := zero_matrix b (Finset.univ : Finset (Fin 1))
  refine ⟨by rw [exact_formula,if_neg bad],rhs,?_⟩
  rw [Ne,pure_iff]
  rw [show basisIntersection A b Finset.univ = Set.univ from rhs]
  simp [bad]
end Corollary57

namespace Corollary57
variable {m n : ℕ}

/-- An empty system can still satisfy the printed identity. This occurs,
for example, whenever infeasibility already follows from nonzero rows. -/
theorem empty_of_nonzero_rows (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (I : Finset (Fin n))
    (bad : ¬ ∃ x : Fin n → ℝ, ∀ i, A i ≠ 0 → (A *ᵥ x) i ≤ b i) :
    splitClosure A b I = ∅ ∧ basisIntersection A b I = ∅ := by
  have he : basisIntersection A b I = ∅ := by
    apply Set.eq_empty_of_forall_notMem
    intro x hx
    apply bad
    refine ⟨x,fun i hi => ?_⟩
    exact (mem_P_B_rows_iff A b {i} x).mp
      (restrictions hx {i} (singleton_mem_𝓑_of_row_ne_zero A hi)).1 i (by simp)
  exact ⟨((printed_iff A b I).mpr (Or.inr he)).trans he,he⟩

/-- Even positive rank does not rescue a contradictory zero row. -/
theorem rank_one_counterexample (I : Finset (Fin 1)) :
    let A : Matrix (Fin 2) (Fin 1) ℝ := !![0;1]
    let b : Fin 2 → ℝ := ![-1,0]
    A.rank = 1 ∧ splitClosure A b I = ∅ ∧ (0 : Fin 1 → ℝ) ∈ basisIntersection A b I := by
  classical
  intro A b
  have z : A 0 = 0 := by ext i; fin_cases i; rfl
  have nz : A 1 ≠ 0 := fun h => by have := congrFun h 0; norm_num [A] at this
  have bad : ¬ zeroRowsOK A b := fun h => by have := h 0 z; norm_num [b] at this
  have nzB : ∀ B ∈ bases A, ∀ i ∈ B, A i ≠ 0 :=
    fun B h i hi => ((mem_𝓑_split_iff A B).mp h.1).ne_zero ⟨i,hi⟩
  refine ⟨?_,by rw [exact_formula,if_neg bad],?_⟩
  · obtain ⟨B,hB,sub⟩ := extend A {1} (singleton_mem_𝓑_of_row_ne_zero _ nz)
    have e : B = {1} := by
      refine Finset.Subset.antisymm ?_ sub
      intro i hi
      fin_cases i
      · exact (nzB B hB 0 hi z).elim
      simp
    rw [← hB.2,e,Finset.card_singleton]
  refine Set.mem_iInter.mpr fun B => Set.mem_iInter.mpr fun hb => ?_
  have h0 : (0 : Fin 1 → ℝ) ∈ P_B A b B := by
    rw [mem_P_B_rows_iff]
    intro i hi
    fin_cases i
    · exact (nzB B hb 0 hi z).elim
    simp [b]
  refine ⟨h0,Set.mem_iInter.mpr fun s => subset_convexHull ℝ _ ?_⟩
  by_cases h : 0 ≤ s.π0
  · exact Or.inl ⟨h0,by simp [split_dot,h]⟩
  have neg : (s.π0 : ℝ) + 1 ≤ 0 := by exact_mod_cast (show s.π0+1 ≤ 0 by omega)
  exact Or.inr ⟨h0,by simpa [split_dot] using neg⟩
end Corollary57
