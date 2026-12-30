/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_FlagBudget

/-! Use the computed selection flags in every recursive projection
preceding the reduced endpoint computations. Host work remains separate. -/
namespace FlatnessBits.FlagExtrema
open Polynomial ProjectionPolynomial
variable {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ) (d : Fin n → ℤ)

def run : Option (Option (ℚ × ℚ) × ℕ) := do
  let (z,t) ← FlagProjection.project A b d
  let (a,u) ← ReducedEndpoints.run z
  return (a,t+u)

theorem certified (n : ℕ) : ∃ p : Polynomial ℕ, ∀ {m : ℕ}
    (U : Matrix (Fin m) (Fin n) ℚ) (v : Fin m → ℚ) (c : Fin n → ℤ),
    ∃ t, run U v c = some (Projection.extrema U v c,t) ∧ t ≤ p.eval (size U v c) := by
  obtain ⟨p,hp⟩ := FlagProjection.certified n
  refine ⟨p+ReductionBudget.transform p,?_⟩
  intro m U v c
  obtain ⟨t,w,ht,hw,hb⟩ := hp U v c
  have he : WordEndpoints.cost (Projection.project U v c) ≤ p.eval (size U v c) :=
    (WordEndpoints.bound _ w hw).trans ((Nat.le_add_left _ _).trans hb)
  have hu := ReductionBudget.bounded (ReducedEndpoints.covers _) he
  refine ⟨t+ReducedEndpoints.cost (Projection.project U v c),?_,?_⟩
  · simp [run,ht,ReducedEndpoints.execution,Projection.extrema]
  · rw [eval_add]
    exact Nat.add_le_add ((Nat.le_add_right _ _).trans hb) hu

theorem agrees {ans : Option (ℚ × ℚ)} {t : ℕ} (h : run A b d = some (ans, t)) :
    ans = Projection.extrema A b d := by
  obtain ⟨_,hp⟩ := certified n
  obtain ⟨_,hu,_⟩ := hp A b d
  exact (congrArg Prod.fst (Option.some.inj (h.symm.trans hu)))

def answer (ans : Option (ℚ × ℚ)) : Prop :=
    match ans with
    | none => rational_matrix_polyhedron A b = ∅
    | some (l,u) =>
      IsLeast (integral_direction_linear_form d '' rational_matrix_polyhedron A b) (l : ℝ) ∧
      IsGreatest (integral_direction_linear_form d '' rational_matrix_polyhedron A b) (u : ℝ)

theorem spec (hc : IsCompact (rational_matrix_polyhedron A b))
    {ans : Option (ℚ × ℚ)} {t : ℕ} (h : run A b d = some (ans, t)) :
    answer A b d ans := by
  rw [agrees A b d h]
  exact Projection.extrema_spec A b d hc

end FlatnessBits.FlagExtrema
