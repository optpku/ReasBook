/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap02.section_2_14.ch2_sec2_14_exercise_2_23.Samples

namespace BrokenLine223
open Set
variable {n : ℕ} {P : Set (Fin n → ℝ)} {l u : Fin n → ℝ} {f : Fin n → ℝ → ℝ}

/-- No segment is needed on an empty interval. -/
def empty {a b : ℝ} (g : ℝ → ℝ) (h : b < a) : PiecewiseLinearOnInterval a b g where
  pieces := 0
  lower := 0
  upper := 0
  slope := 0
  intercept := 0
  lower_le_upper i := Fin.elim0 i
  cover := by simp [Icc_eq_empty_of_lt h]
  eq_affine i := Fin.elim0 i

def point (a : ℝ) (g : ℝ → ℝ) : PiecewiseLinearOnInterval a a g where
  pieces := 1
  lower := fun _ => a
  upper := fun _ => a
  slope := 0
  intercept := fun _ => g a
  lower_le_upper _ := le_rfl
  cover := fun x hx => mem_iUnion.mpr ⟨0,hx⟩
  eq_affine _ x hx := by
    have e : x = a := le_antisymm hx.2 hx.1
    simp [e]

/-- The actual chord coefficients supply the old matrix formulation,
including both lifting and projection with objective equality. -/
theorem from_samples (poly : P.IsPolytope ℝ) (box : P ⊆ Icc l u)
    (D : ∀ i, Knots (l i) (u i)) (v : ∀ i, (D i).Ix → ℝ)
    (hv : ∀ i, (D i).Compatible (v i)) :
    Nonempty (MixedIntegerLinearFormulation n P
      (separableObjective (fun i => (D i).interpolate (v i)))) :=
  separable_piecewise_linear_maximization_has_milp_formulation P l u _ poly box
    (fun i => (D i).pieces (v i) ((D i).realizes (v i) (hv i)))

/-- A finite partition need only be given on nontrivial coordinate
intervals. No assumption about the values of f outside the box. -/
theorem exercise_2_23 (poly : P.IsPolytope ℝ) (box : P ⊆ Icc l u)
    (hf : ∀ i, l i < u i → ContinuousOn (f i) (Icc (l i) (u i)) ∧
      ∃ D : Knots (l i) (u i), D.Interiors (f i)) :
    Nonempty (MixedIntegerLinearFormulation n P (separableObjective f)) := by
  classical
  apply separable_piecewise_linear_maximization_has_milp_formulation P l u f poly box
  intro i
  apply Classical.choice
  rcases lt_trichotomy (l i) (u i) with h | e | h
  · obtain ⟨hc,D,hd⟩ := hf i h
    exact ⟨D.pieces (f i ∘ D.t) (D.realizes_samples hd hc)⟩
  · rw [e]; exact ⟨point _ _⟩
  exact ⟨empty _ h⟩

/-- From an existing formula on a larger interval one can also use
arbitrary box bounds, without having to insert the two new endpoints. -/
def restrict {a b c d : ℝ} {g : ℝ → ℝ} (h : Icc a b ⊆ Icc c d)
    (H : PiecewiseLinearOnInterval c d g) : PiecewiseLinearOnInterval a b g :=
  ⟨H.pieces,H.lower,H.upper,H.slope,H.intercept,H.lower_le_upper,
    h.trans H.cover,H.eq_affine⟩

end BrokenLine223
