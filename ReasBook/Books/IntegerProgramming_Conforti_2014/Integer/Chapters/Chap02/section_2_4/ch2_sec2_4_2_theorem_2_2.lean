/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import Mathlib

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap02.section_2_4.ch2_sec2_4_1_proposition_2_5
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap02.section_2_4.ch2_sec2_4_2_theorem_2_1

namespace Matrix

/-- Integer equivalence and domination of every set packing row valid on
the integer points. Taking all the rows of any equivalent formulation
gives containment of its relaxation. -/
theorem theorem_2_2 {m n : ℕ} (A : Matrix (Fin m) (Fin n) Bool) :
    A.setPackingFamily = A.intersectionGraph.maximalCliqueConstraintFamily ∧
    ∀ x : Fin n → ℝ, (∀ v, x v ∈ Set.Icc (0 : ℝ) 1) →
      (∀ K ∈ A.intersectionGraph.maximalCliques, K.sum x ≤ 1) →
      ∀ Q : Finset (Fin n), (∀ z ∈ A.setPackingFamily, Q.sum z ≤ 1) → Q.sum x ≤ 1 := by
  classical
  refine ⟨(A.setPackingFamily_eq_stableSetFamily_iff_eq_maximalCliqueConstraintFamily).mp
    A.setPackingFamily_eq_stableSetFamily,?_⟩
  intro x hx hk Q valid
  have cl : A.intersectionGraph.IsClique (Q : Set (Fin n)) := by
    intro u hu v hv ne
    by_contra bad
    let z : Fin n → ℤ := fun w => if w = u ∨ w = v then 1 else 0
    have hz : z ∈ A.setPackingFamily := by
      rw [A.setPackingFamily_eq_stableSetFamily,SimpleGraph.mem_stableSetFamily_iff,
        SimpleGraph.isIndepSet_iff]
      refine ⟨fun w => by unfold z; split <;> simp,?_⟩
      intro i hi j hj hij
      simp [Function.mem_support,z] at hi hj
      replace hi : i = u ∨ i = v := or_iff_not_imp_left.mpr hi
      replace hj : j = u ∨ j = v := or_iff_not_imp_left.mpr hj
      rcases hi with rfl|rfl <;> rcases hj with rfl|rfl <;>
        first | exact bad | exact fun h => bad h.symm | exact (hij rfl).elim
    have hle : ∑ i ∈ ({u,v} : Finset _), z i ≤ Q.sum z :=
      Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.insert_subset hu (Finset.singleton_subset_iff.mpr hv)) (by
          intro i _ _; unfold z; split <;> simp)
    have h := hle.trans (valid z hz)
    rw [Finset.sum_pair ne] at h
    norm_num [z] at h
  obtain ⟨L,sub,hm⟩ := Finite.exists_le_maximal (p := A.intersectionGraph.IsClique) cl
  apply le_trans _ (hk L.toFinset ((SimpleGraph.mem_maximalCliques_iff _ _).mpr (by simpa using hm)))
  exact Finset.sum_le_sum_of_subset_of_nonneg (fun _ h => Set.mem_toFinset.mpr (sub h))
    (fun i _ _ => (hx i).1)

end Matrix
