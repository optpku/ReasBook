/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_WordPrintedLimit
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_TableUniform

/-! Bit lengths during a reverse sweep of a column in the printed
reduction procedure. The earlier columns have already been reduced.
This gives a linear increment in the exponent bounding all coefficients. -/
namespace FlatnessBits.SweepWidth
open Conforti96 RationalOrthogonal RationalSweep RestoreSize InnerProductSpace
open scoped RealInnerProductSpace Matrix
variable {n : ℕ} {B : RationalBasis n} {V : Change n} {a w : ℕ}

def Width (V : Change n) (w : ℕ) : Prop := ∀ i j, EncodingSize.integer (V i j) ≤ w

def Bound (B : RationalBasis n) (V : Change n) (a : ℕ) : Prop :=
  ∀ j k, k < j → |(coeff B V j k : ℝ)| ≤ (2:ℝ)^a

def Ready (B : RationalBasis n) (V : Change n) (j : Fin n) : Prop :=
  ∀ i, i < j → ∀ l, l < i → |(coeff B V i l : ℝ)| ≤ 1/2

theorem size (h : Width V w) : matrixSize V ≤ n * (n * w) :=
  ScanUniform.sum_le _ le_rfl fun i ↦ ScanUniform.sum_le _ le_rfl (h i)

theorem round_abs {x : ℝ} (h : |x| ≤ (2:ℝ)^a) :
    |(round x : ℝ)| ≤ 2 * (2:ℝ)^a := by
  have h1 : (1:ℝ) ≤ 2^a := one_le_pow₀ (by norm_num)
  have h2 := abs_sub_round x
  have h3 := abs_sub (x : ℝ) (x - round x)
  rw [sub_sub_cancel] at h3
  linarith

theorem digits {x : ℚ} (h : |(x : ℝ)| ≤ (2:ℝ)^a) :
    EncodingSize.integer (-round x) ≤ a + 3 := by
  have hr := round_abs h
  rw [Rat.round_cast, ← pow_succ'] at hr
  have ha : |round x| ≤ (2:ℤ)^(a+1) := by exact_mod_cast hr
  rw [← Int.natCast_natAbs] at ha
  have hb : (round x).natAbs ≤ (2:ℕ)^(a+1) := by exact_mod_cast ha
  rw [EncodingSize.integer_eq, Int.natAbs_neg]
  refine Nat.add_le_add_right (Nat.size_le.mpr ?_) 1
  exact hb.trans_lt (pow_lt_pow_right₀ (by decide) (by omega))

theorem width_step {j k : Fin n} (hk : k < j) (hw : Width V w) (h : Bound B V a) :
    Width (shear B V j k) (w + (a+4)) := by
  intro i l
  rw [shear]
  by_cases hl : l = j
  · subst l
    rw [Matrix.mul_transvection_apply_same]
    have hd := digits (h j k hk)
    have hm := (integer_mul (-round (coeff B V j k)) (V i k)).trans
      (Nat.add_le_add hd (hw i k))
    have := hw i j
    exact (FractionExpr.integer_add_max _ _).trans (by omega)
  · rw [Matrix.mul_transvection_apply_of_ne _ _ _ _ hl]
    exact (hw i l).trans (Nat.le_add_right _ _)

theorem others (hu : IsUnit V.det) {j k : Fin n} (hk : k < j) (i l : Fin n) (hi : i ≠ j) :
    (coeff B (shear B V j k) i l : ℝ) = (coeff B V i l : ℝ) := by
  let q := round (coeff B V j k)
  have hv := RationalBasis.mulTransvection_isUnit_det V hu hk.ne (-q)
  rw [shear, coeff_real B _ hv, coeff_real B V hu]
  exact GramSchmidtUpdate.coefficient_eq_of_apply_eq_of_gramSchmidtBasis_eq _ _ i l
    ((B.basisAfterUnimodular_mulTransvection_apply V hu hk.ne (-q) i).trans (if_neg hi))
    (B.basisAfterUnimodular_mulTransvection_gramSchmidtBasis V hu hk q)

theorem changed (hu : IsUnit V.det) {j k : Fin n} (hk : k < j) (l : Fin n) :
    (coeff B (shear B V j k) j l : ℝ) =
      (coeff B V j l : ℝ) - (round (coeff B V j k) : ℝ) * (coeff B V k l : ℝ) := by
  let q := round (coeff B V j k)
  have hv := RationalBasis.mulTransvection_isUnit_det V hu hk.ne (-q)
  have hg := B.basisAfterUnimodular_mulTransvection_gramSchmidtBasis V hu hk q
  rw [shear, coeff_real B _ hv, coeff_real B V hu, coeff_real B V hu]
  unfold gram_schmidt_coefficient
  rw [← hg, B.basisAfterUnimodular_mulTransvection_apply_same_sub V hu hk.ne q,
    inner_sub_left, real_inner_smul_left, sub_div, mul_div_assoc]

theorem increase (hu : IsUnit V.det) {j k : Fin n} (hk : k < j)
    (h : Bound B V a) (hr : Ready B V j) :
    Bound B (shear B V j k) (a+1) := by
  intro i l hl
  have h1 : (1:ℝ) ≤ 2^a := one_le_pow₀ (by norm_num)
  rw [pow_succ]
  by_cases hi : i = j
  · subst i
    let q := round (coeff B V j k)
    have hv := RationalBasis.mulTransvection_isUnit_det V hu hk.ne (-q)
    rcases lt_trichotomy l k with hlt | he | hgt
    · rw [changed hu hk]
      refine (abs_sub _ _).trans ?_
      rw [abs_mul]
      have hq := round_abs (h j k hk)
      rw [Rat.round_cast] at hq
      have hm := mul_le_mul hq (hr k hk l hlt) (abs_nonneg _) (by positivity)
      linarith [h j l hl]
    · subst l
      rw [shear, coeff_real B _ hv, B.basisAfterUnimodular_mulTransvection_coefficient V hu hk q]
      unfold q
      rw [nearest B V hu]
      exact (abs_sub_round _).trans (by linarith)
    · rw [shear, coeff_real B _ hv,
        B.basisAfterUnimodular_mulTransvection_coefficient_of_lt V hu hk hgt q, ← coeff_real B V hu]
      linarith [h j l hl]
  · rw [others hu hk _ _ hi]
    linarith [h i l hl]

end FlatnessBits.SweepWidth
