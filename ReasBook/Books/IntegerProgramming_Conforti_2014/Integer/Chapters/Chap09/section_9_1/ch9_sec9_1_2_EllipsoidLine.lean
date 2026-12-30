/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_remark_9_9.Algorithm
import Mathlib.Algebra.Order.Round

/-! Remark 9.9 on the line. All decisions and outputs use exact rational
arithmetic. These are functional correctness results, with no assumption or
claim about the cost of implementing division on a bit machine. -/

open FlatnessSupport FlatnessGeometry
open scoped Matrix

namespace FlatnessBits.EllipsoidLine

abbrev Shape := Matrix (Fin 1) (Fin 1) ℚ
abbrev Center := Fin 1 → ℚ
abbrev Answer := Sum (Fin 1 → ℤ) (Fin 1 → ℤ)
abbrev Cert (P : Set (Fin 1 → ℝ)) :=
  Sum (IntegralPointCertificate P) (EllipsoidFlatDirectionCertificate P)

/-- A displacement coefficient of magnitude at most two gives radius at
least one half. Otherwise the unit direction has width at most one. -/
def solve (C : Shape) (a : Center) : Answer :=
  if |C 0 0| ≤ 2 then .inl (fun _ ↦ round (a 0)) else .inr (fun _ ↦ 1)

/-- The affine-image convention uses the reciprocal displacement coefficient. -/
def solveImage (C : Shape) (a : Center) : Answer :=
  solve (Matrix.of fun _ _ ↦ (C 0 0)⁻¹) a

theorem line_mem (C : Shape) (a : Center) (x : Fin 1 → ℝ) :
    x ∈ E C a ↔ |(C 0 0 : ℝ)| * |x 0 - (a 0 : ℝ)| ≤ 1 := by
  rw [mem_E, euclideanNorm, EuclideanSpace.norm_eq]
  simp [Matrix.mulVec, dotProduct, Real.norm_eq_abs,
    Real.sqrt_sq_eq_abs, abs_mul, -Rat.norm_cast_real]

theorem rounded_mem (C : Shape) (a : Center) (hc : |C 0 0| ≤ 2) :
    Int.cast ∘ (fun _ : Fin 1 ↦ round (a 0)) ∈ E C a := by
  rw [line_mem, Function.comp_apply, abs_sub_comm]
  have h₁ : |(C 0 0 : ℝ)| ≤ 2 := by exact_mod_cast hc
  have h₂ : |(a 0 : ℝ) - (round (a 0) : ℝ)| ≤ 1/2 := by
    have hh := (Rat.cast_le (K := ℝ)).mpr (abs_sub_round (a 0))
    push_cast at hh
    exact hh
  exact (mul_le_mul h₁ h₂ (abs_nonneg _) (by norm_num)).trans (by norm_num)

theorem narrow_width (C : Shape) (a : Center) (hc : 2 ≤ |C 0 0|) :
    directional_width (E C a) (fun _ ↦ 1) ≤ ellipsoid_flatness_bound 1 := by
  let f := integral_direction_linear_form (fun _ : Fin 1 ↦ 1)
  have hn : (f '' E C a).Nonempty :=
    ⟨_, _, center_mem_euclideanEllipsoid _ _, rfl⟩
  have hb (x : Fin 1 → ℝ) (hx : x ∈ E C a) : |f x - (a 0 : ℝ)| ≤ 1/2 := by
    have h₁ : (2 : ℝ) ≤ |(C 0 0 : ℝ)| := by exact_mod_cast hc
    have h₂ := (line_mem C a x).mp hx
    have h₃ := (mul_le_mul_of_nonneg_right h₁ (abs_nonneg _)).trans h₂
    rw [show f x = x 0 by simp [f,integral_direction_linear_form,dotProduct]]
    linarith
  have hu : sSup (f '' E C a) ≤ (a 0 : ℝ) + 1/2 := by
    apply csSup_le hn
    rintro _ ⟨x,hx,rfl⟩
    linarith [(abs_le.mp (hb x hx)).2]
  have hl : (a 0 : ℝ) - 1/2 ≤ sInf (f '' E C a) := by
    apply le_csInf hn
    rintro _ ⟨x,hx,rfl⟩
    linarith [(abs_le.mp (hb x hx)).1]
  change sSup (f '' E C a) - sInf (f '' E C a) ≤ ellipsoid_flatness_bound 1
  rw [show ellipsoid_flatness_bound 1 = 1 by norm_num [ellipsoid_flatness_bound]]
  linarith

theorem solve_correct (C : Shape) (a : Center) (_hC : IsUnit C.det) :
    ∃ c : Cert (E C a), encodeAnswer (solve C a) = encodeSharp c := by
  unfold solve
  split
  · rename_i hc
    exact ⟨.inl ⟨_, rounded_mem C a hc⟩,rfl⟩
  · rename_i hc
    have hd : (fun _ : Fin 1 ↦ (1:ℤ)) ≠ 0 := by
      intro h
      have := congrFun h 0
      simp at this
    have hw := narrow_width C a (le_of_not_ge hc)
    exact ⟨.inr ⟨⟨_,hd,hw.trans (ellipsoidFlatnessBound_le_flatDirectionBound 1)⟩,hw⟩,rfl⟩

theorem solveImage_eq (C : Shape) (a : Center) :
    solveImage C a = solve C⁻¹ a := by
  simp [solveImage,solve,Matrix.inv_subsingleton,Ring.inverse_eq_inv]

theorem solveImage_correct (C : Shape) (a : Center) (hC : IsUnit C.det) :
    ∃ c : Cert (rational_ellipsoid C a), encodeAnswer (solveImage C a) = encodeSharp c := by
  rw [image_eq_E_inv hC, solveImage_eq]
  exact solve_correct C⁻¹ a (Matrix.isUnit_nonsing_inv_det C hC)

end FlatnessBits.EllipsoidLine
