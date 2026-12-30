/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap01.section_1_7.ch1_sec1_7_exercise_1_5.Completion

namespace Relative15
open MilpBranchAndBound
open Matrix
variable {m n r : ℕ} {P : MixedIntegerLinearProgram m n r} {p : ℝ}
  {t : State n r}

/-- A signed single-coordinate row in the flattened LP space. -/
theorem row (N : Node n r) (j : Fin n) (a b : ℝ) :
    linearConstraintChild N (N ∩ {y | a*y.1 j ≤ b}) := by
  let A : Matrix (Fin 1) (Fin (n+r)) ℝ := fun _ => Pi.single (j.castAdd r) a
  refine ⟨1,A,fun _ => b,congrArg (fun s => N ∩ s) ?_⟩
  ext y
  rw [Equiv.image_symm_eq_preimage,Set.mem_preimage,mem_polyhedron_le_set_iff]
  have e (i : Fin 1) : (A *ᵥ (Fin.appendEquiv n r) y) i = a*y.1 j := by
    change Pi.single (j.castAdd r) a ⬝ᵥ Fin.append y.1 y.2 = _
    rw [single_dotProduct,Fin.append_left]
  simp [Pi.le_def,e]

theorem split_valid (P : MixedIntegerLinearProgram m n r)
    (N : Node n r) (x : MixedRealPoint n r) (j : Fin n)
    (frac : ¬ ∃ k : ℤ, x.1 j = k) :
    admissibleChildren P N x [leftChild N j (x.1 j),rightChild N j (x.1 j)] := by
  refine ⟨le_rfl,?_,?_,?_⟩
  · simp only [List.mem_cons,List.not_mem_nil,or_false]
    rintro C (rfl|rfl)
    · simpa [leftChild] using row N j 1 (⌊x.1 j⌋ : ℤ)
    · simpa [rightChild] using row N j (-1) (-(⌈x.1 j⌉ : ℤ) : ℝ)
  · simp only [List.mem_cons,List.not_mem_nil,or_false]
    rintro C (rfl|rfl) h
    · exact frac ⟨_,le_antisymm h.2 (Int.floor_le _)⟩
    · exact frac ⟨_,le_antisymm (Int.le_ceil _) h.2⟩
  · intro y hy hN
    obtain ⟨k,hk⟩ := ((P.mem_feasibleSet_iff y).mp hy).2.2.2 j
    rcases le_total (k : ℝ) (x.1 j) with e|e
    · refine ⟨leftChild N j (x.1 j),by simp,hN,?_⟩
      rw [Set.mem_setOf_eq,hk]; exact_mod_cast Int.le_floor.mpr e
    · refine ⟨rightChild N j (x.1 j),by simp,hN,?_⟩
      rw [Set.mem_setOf_eq,hk]; exact_mod_cast Int.ceil_le.mpr e

theorem in_root (run : Run P p t) : ∀ N ∈ t.activeNodes, N ⊆ P.lpRelaxation := by
  induction run with
  | refl => simp
  | tail _ step ih =>
    cases step with
    | branch a b L o N x children next solved go fractional valid order =>
      intro C hc
      have h := order.mem_iff.mp hc
      simp only [List.mem_append] at h
      rcases h with (h|h)|h
      · obtain ⟨q,A,d,eq⟩ := valid.2.1 C h
        rw [eq]
        exact Set.inter_subset_left.trans (ih N (by simp))
      · exact ih C (by simp [h])
      · exact ih C (by simp [h])
    | _ =>
      intro C hc
      rcases List.mem_append.mp hc with h|h <;> exact ih C (by simp [h])

/-- Once Step 3 has produced an LP maximizer, an actual successor
exists, including when the incumbent is absent and branching is needed. -/
theorem successor {a b : List (Node n r)} {N x}
    (run : Run P p t) (pick : t.activeNodes = a ++ N :: b) (solved : Solved P N x) :
    ∃ s, Step P p t s := by
  have hx := in_root run N (by simp [pick]) solved.1
  obtain ⟨list,L,o⟩ := t
  change list = _ at pick
  subst list
  rcases le_or_gt (cut p (P.objectiveValue x) : WithBot ℝ) L with stop|go
  · exact ⟨_,.prune a b L o N x solved stop⟩
  by_cases feasible : x ∈ P.feasibleSet
  · exact ⟨_,.update a b L o N x solved go feasible⟩
  obtain ⟨j,frac⟩ : ∃ j, ¬ ∃ k : ℤ, x.1 j = k := by
    by_contra! all
    have h := (P.mem_lpRelaxation_iff x).mp hx
    exact feasible ((P.mem_feasibleSet_iff x).mpr ⟨h.1,h.2.1,h.2.2,all⟩)
  exact ⟨_,.branch a b L o N x _ _ solved go feasible
    (split_valid P N x j frac) (List.Perm.refl _)⟩

end Relative15
