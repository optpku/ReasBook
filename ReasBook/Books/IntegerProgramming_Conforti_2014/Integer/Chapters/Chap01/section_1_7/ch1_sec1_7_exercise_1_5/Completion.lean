/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap01.section_1_7.ch1_sec1_7_exercise_1_5.Nodes

namespace Relative15
open MilpBranchAndBound
variable {m n r : ℕ} {P : MixedIntegerLinearProgram m n r} {p : ℝ} {t : State n r}

/-- A finite execution only requires local transitions. Neither the
incumbent invariant nor an upper bound is part of the input. -/
def Run (P : MixedIntegerLinearProgram m n r) (p : ℝ) (t : State n r) :=
  Relation.ReflTransGen (Step P p) (initial P.lpRelaxation ⊥ none) t

theorem invariants (run : Run P p t) : Consistent P t ∧ Covered P p t := by
  induction run with
  | refl => exact start P p
  | tail _ step ih => exact ⟨consistent step ih.1,covered step ih.2⟩

theorem finished (run : Run P p t) (done : t.activeNodes = []) (hne : P.feasibleSet.Nonempty) :
    ∃ x, t.incumbent = some x ∧ x ∈ P.feasibleSet ∧
      t.lowerBound = P.objectiveValue x ∧
      ∀ y ∈ P.feasibleSet, cut p (P.objectiveValue y) ≤ P.objectiveValue x := by
  obtain ⟨spec,cov⟩ := invariants run
  have all (y) (hy : y ∈ P.feasibleSet) :
      (cut p (P.objectiveValue y) : WithBot ℝ) ≤ t.lowerBound :=
    (cov y hy).resolve_right (by simp [done])
  cases e : t.incumbent with
  | none =>
      obtain ⟨y,hy⟩ := hne
      exact (first p _ ((spec.1 e) ▸ all y hy)).elim
  | some x =>
      obtain ⟨hx,hval⟩ := spec.2 x e
      exact ⟨x,rfl,hx,hval.symm,fun y hy =>
        WithBot.coe_le_coe.mp ((all y hy).trans hval.ge)⟩

theorem no_incumbent_iff (run : Run P p t) (done : t.activeNodes = []) :
    t.incumbent = none ↔ P.feasibleSet = ∅ := by
  constructor
  · intro e
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro y hy
    obtain ⟨x,hx,_⟩ := finished run done ⟨y,hy⟩
    simp [e] at hx
  · intro emp
    cases e : t.incumbent with
    | none => rfl
    | some x =>
        have h := ((invariants run).1.2 x e).1
        simp [emp] at h

/-- Positive attained optimum, as in the exercise. The factor is even
clamped to zero when the requested tolerance exceeds 100 percent. -/
theorem exercise_1_5 (hp : 0 ≤ p) {z : ℝ} (hz : 0 < z)
    (opt : IsGreatest P.objectiveValues z)
    (run : Run P p t) (done : t.activeNodes = []) :
    ∃ x, t.incumbent = some x ∧ x ∈ P.feasibleSet ∧ t.lowerBound = P.objectiveValue x ∧
      0 ≤ P.objectiveValue x ∧ 1 - p/100 ≤ P.objectiveValue x / z := by
  obtain ⟨y,hy,ey⟩ := opt.1
  obtain ⟨x,e,hx,hval,all⟩ := finished run done ⟨y,hy⟩
  have h := all y hy
  rw [ey,positive_cut hp hz] at h
  exact ⟨x,e,hx,hval,(mul_nonneg (le_max_left ..) hz.le).trans h,
    (le_div_iff₀ hz).mpr ((mul_le_mul_of_nonneg_right (le_max_right ..) hz.le).trans h)⟩

theorem negative_impossible (hp : p < 0) {z : ℝ} (hz : 0 < z)
    (opt : IsGreatest P.objectiveValues z) {x} (hx : x ∈ P.feasibleSet) :
    ¬ (1-p/100 ≤ P.objectiveValue x / z) := by
  have bound : P.objectiveValue x / z ≤ 1 :=
    (div_le_iff₀ hz).mpr (by simpa using (show P.objectiveValue x ≤ z from opt.2 ⟨x,hx,rfl⟩))
  linarith

theorem exact_zero (run : Run P 0 t) (done : t.activeNodes = []) (hne : P.feasibleSet.Nonempty) :
    ∃ x, t.incumbent = some x ∧ x ∈ P.feasibleSet ∧
      IsGreatest P.objectiveValues (P.objectiveValue x) := by
  obtain ⟨x,e,hx,_,all⟩ := finished run done hne
  refine ⟨x,e,hx,⟨x,hx,rfl⟩,?_⟩
  rintro _ ⟨y,hy,rfl⟩
  simpa [cut] using all y hy

/-- A local test cannot justify stopping while a sibling remains. -/
theorem sibling :
    cut 10 10 ≤ 9 ∧ ¬ (1-(10:ℝ)/100 ≤ 9/20) ∧ ¬ cut 10 20 ≤ 9 := by
  norm_num [cut]

end Relative15
