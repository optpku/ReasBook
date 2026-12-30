/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

module

public import Mathlib
public import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap01.section_1_1.ch1_sec1_1_definition_1_6

public section

/-!
Assignment constraints for permutation matrices.

Definition 2.60 is already formalized by the reusable owner
`assignmentProblemFeasibleSet`, together with its source-form membership
criterion `mem_assignmentProblemFeasibleSet_iff`.
-/

/- Definition 2.60 (Assignment constraints for permutation matrices): for `n ∈ ℤ≥1`, the set
`𝒜 = {x ∈ {0, 1}^{n × n} : ∑ i, x i j = 1 ∀ j, ∑ j, x i j = 1 ∀ i}` is formalized by the
existing feasible-set owner `assignmentProblemFeasibleSet`. -/
#check assignmentProblemFeasibleSet

#check mem_assignmentProblemFeasibleSet_iff

#check mem_assignmentProblemFeasibleSet_iff_mem_doublyStochastic_and_zeroOne

theorem exercise_2_20 {n : ℕ} (x : Matrix (Fin n) (Fin n) ℝ) :
    x ∈ assignmentProblemFeasibleSet ↔ ∃ σ : Equiv.Perm (Fin n), x = σ.permMatrix ℝ := by
  constructor
  · intro h
    obtain ⟨col,row,bit⟩ := mem_assignmentProblemFeasibleSet_iff.mp h
    have unique (v : Fin n → ℝ) (hv : ∀ i, v i = 0 ∨ v i = 1) (hs : ∑ i, v i = 1)
        {i k} (hi : v i = 1) (hk : v k = 1) : i = k := by
      by_contra hne
      have hle : ∑ j ∈ ({i,k} : Finset _), v j ≤ ∑ j, v j :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (by
          intro j _ _; rcases hv j with e|e <;> simp [e])
      norm_num [hne,hi,hk,hs] at hle
    have one (i) : ∃ j, x i j = 1 := by
      obtain ⟨j,_,hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero
        (show ∑ j, x i j ≠ 0 by rw [row]; norm_num)
      exact ⟨j,(bit i j).resolve_left hj⟩
    choose f hf using one
    have inj : Function.Injective f := by
      intro i k e
      exact unique (fun l => x l (f i)) (fun l => bit l _) (col _) (hf i) (e.symm ▸ hf k)
    refine ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp inj),?_⟩
    ext i j
    simp only [PEquiv.toMatrix_apply, Option.mem_def, Equiv.toPEquiv_apply,
      Equiv.ofBijective_apply, Option.some.injEq]
    split
    · next e => rw [← e]; exact hf i
    · next e => exact (bit i j).resolve_right fun h' => e (unique (x i) (bit i) (row i) (hf i) h')
  · rintro ⟨σ,rfl⟩
    apply mem_assignmentProblemFeasibleSet_iff_mem_doublyStochastic_and_zeroOne.mpr
    refine ⟨permMatrix_mem_doublyStochastic,fun i j => ?_⟩
    simp only [PEquiv.toMatrix_apply]
    split <;> simp
