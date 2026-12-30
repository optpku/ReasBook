/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_RoutineRun
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_VectorNonzero
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_WidthComparison
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_WordShapeInverse

/-! Check a supplied integer direction. A zero field vector short-circuits
the width test. The subtotal includes nonzero detection, the executed
width arithmetic and, for displacement input, the column solves. Host
packing, dispatch and tabulation remain outside this subtotal. -/
namespace FlatnessBits.WordDirection
open Polynomial FlatnessGeometry
variable {n : ℕ}

def nonzero (d : Fin n → ℤ) : Bits × ℕ :=
  RoutineRun.run VectorNonzero.routine (vector d) ⟨_,VectorNonzero.emits d⟩

theorem nonzero_spec (d : Fin n → ℤ) :
    nonzero d = ([decide (d ≠ 0)],VectorNonzero.cost (List.ofFn d)) :=
  RoutineRun.exact_run _ (VectorNonzero.exact_steps d)

def run (B : Columns.Shape n) (d : Fin n → ℤ) : Option (Bool × ℕ) :=
  match nonzero d with
  | ([false],t) => some (false,t)
  | ([true],t) => (WidthComparison.run B d).map fun z ↦ (z.1,t + z.2)
  | _ => none

def cost (B : Columns.Shape n) (d : Fin n → ℤ) :=
  VectorNonzero.cost (List.ofFn d) +
    if d = 0 then 0 else FractionEval.steps (WidthComparison.expr B d)

theorem execution (B : Columns.Shape n) (d : Fin n → ℤ) :
    run B d = some (decide (d ≠ 0) && WidthFourth.small B d,cost B d) := by
  rw [run,nonzero_spec,cost]
  by_cases h : d = 0 <;> simp [h,WidthComparison.execution]

theorem certified : ∃ p : Polynomial ℕ, ∀ {n : ℕ} (B : Columns.Shape n) (d : Fin n → ℤ),
    ∃ t, run B d = some (decide (d ≠ 0) && WidthFourth.small B d,t) ∧
      t ≤ p.eval (WidthEnergy.size B d) := by
  obtain ⟨p,hp⟩ := WidthComparison.polynomial
  refine ⟨2*X+3+p,?_⟩
  intro n B d
  refine ⟨_,execution B d,?_⟩
  have hn : VectorNonzero.cost (List.ofFn d) ≤ (vector d).length + 3 :=
    VectorNonzero.bound _
  rw [RestoreSize.vector_bits] at hn
  simp only [cost,eval_add,eval_mul,eval_X,eval_ofNat]
  refine Nat.add_le_add (hn.trans (by unfold WidthEnergy.size; omega)) ?_
  split
  · exact Nat.zero_le _
  · exact hp B d

theorem image (B : Columns.Shape n) (a : Fin n → ℚ) (d : Fin n → ℤ) (h : IsUnit B.det) :
    (decide (d ≠ 0) && WidthFourth.small B d) = true ↔
      d ≠ 0 ∧ directional_width (rational_ellipsoid B a) d ≤ ellipsoid_flatness_bound n := by
  rw [Bool.and_eq_true,decide_eq_true_eq,WidthComparison.image B a d h]

theorem accepts (B : Columns.Shape n) (a : Fin n → ℚ) (d : Fin n → ℤ) (h : IsUnit B.det) :
    (∃ t, run B d = some (true,t)) ↔
      d ≠ 0 ∧ directional_width (rational_ellipsoid B a) d ≤ ellipsoid_flatness_bound n := by
  rw [← image B a d h,execution]
  simp

def fromDisplacement (C : Columns.Shape n) (d : Fin n → ℤ) : Option (Bool × ℕ) := do
  let (B,t) ← WordShapeInverse.run C
  let (ok,u) ← run B d
  return (ok,t+u)

theorem displacement (n : ℕ) : ∃ p : Polynomial ℕ, ∀ (C : Columns.Shape n) (d : Fin n → ℤ),
    IsUnit C.det → ∃ t, fromDisplacement C d =
      some (decide (d ≠ 0) && WidthFourth.small (Checked.shapeInverse C) d,t) ∧
      t ≤ p.eval (WidthEnergy.size C d) := by
  obtain ⟨p,hp⟩ := WordShapeInverse.polynomial n
  obtain ⟨q,hq⟩ := certified
  refine ⟨p + q.comp (p+X),?_⟩
  intro C d h
  obtain ⟨t,ht,hb⟩ := hq (Checked.shapeInverse C) d
  have hc := (hp C h).trans (evalMono p (Nat.le_add_right _ (EncodingSize.integerVector d)))
  refine ⟨WordShapeInverse.cost C + t,?_,?_⟩
  · simp [fromDisplacement,WordShapeInverse.execution C h,ht]
  · rw [eval_add,eval_comp,eval_add,eval_X]
    unfold WidthEnergy.size at *
    exact Nat.add_le_add (by omega) (hb.trans (evalMono q (by omega)))

theorem accepts_displacement (C : Columns.Shape n) (a : Fin n → ℚ) (d : Fin n → ℤ)
    (h : IsUnit C.det) : (∃ t, fromDisplacement C d = some (true,t)) ↔
      d ≠ 0 ∧ directional_width (FlatnessGeometry.E C a) d ≤ ellipsoid_flatness_bound n := by
  obtain ⟨_,hp⟩ := displacement n
  obtain ⟨t,ht,_⟩ := hp C d h
  rw [ht,← WidthFourth.exact_width C a d h]
  simp

end FlatnessBits.WordDirection
