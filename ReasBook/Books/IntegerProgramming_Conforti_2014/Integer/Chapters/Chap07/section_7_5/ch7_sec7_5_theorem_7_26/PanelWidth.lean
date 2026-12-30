/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap07.section_7_5.ch7_sec7_5_theorem_7_26.PanelCost

/-! From the product bound of Chapter 9 to an individual integer
direction satisfying the Chapter 7 reconstruction tolerance. -/
namespace EllipsoidCut.Grid.ShapePanel
open EncodingSize FixedQuery FlatnessBits FlatnessBits.Columns
open scoped Matrix
variable {n : ℕ} {Q : Shape n} {U : ZMatrix n}

def column (U : ZMatrix n) (j : Fin n) : Vec n := fun i => (U i j : ℚ)

lemma integral (U : ZMatrix n) (j : Fin n) : clears 1 (column U j) :=
  fun i => ⟨U i j, by simp [column]⟩

lemma nonzero (hu : IsUnit U.det) (j : Fin n) : ∃ i, column U j i ≠ 0 := by
  by_contra! h
  exact hu.ne_zero (Matrix.det_eq_zero_of_column_eq_zero j (by simpa [column] using h))

lemma real_det (A : Shape n) : (realMat A).det = (A.det : ℝ) :=
  ((Rat.castHom ℝ).map_det A).symm

lemma real_bound (hq : (realMat Q).PosDef) (hu : IsUnit U.det) :
    (realMat (change (factorMap Q) U)).det^2 ≤ 4^n * (realMat Q).det := by
  have hu' : (U.map (Int.castRingHom ℚ)).det^2 = 1 := by
    change ((Int.castRingHom ℚ).mapMatrix U).det^2 = 1
    rw [← RingHom.map_det]
    rcases Int.isUnit_iff.mp hu with h|h <;> simp [h]
  rw [real_det,real_det,change,Matrix.det_mul,← Rat.cast_pow,mul_pow,hu',mul_one]
  exact_mod_cast det_bound hq

lemma factor_le (n : ℕ) : factor n ≤ ((2:ℝ)^n)^n := by
  rw [factor,← pow_mul,← Real.rpow_natCast]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  push_cast
  nlinarith [sq_nonneg (n:ℝ),Nat.cast_nonneg (α:=ℝ) n]

lemma product_le (hq : (realMat Q).PosDef) (hu : IsUnit U.det)
    (hp : ProductBound (change (factorMap Q) U)) :
    let D := change (factorMap Q) U
    (∏ i, 4*(len D i)^2) ≤ (4*((2:ℝ)^n)^2*4)^n * (realMat Q).det := by
  let D := change (factorMap Q) U
  have ha : (∏ i, len D i) ≤ ((2:ℝ)^n)^n * |(realMat D).det| :=
    hp.trans (mul_le_mul_of_nonneg_right (factor_le n) (abs_nonneg _))
  have hb := pow_le_pow_left₀ (Finset.prod_nonneg (s:=Finset.univ)
    fun i _ => (show 0 ≤ len D i from _root_.norm_nonneg _)) ha 2
  rw [mul_pow,sq_abs,← pow_mul,mul_comm n 2,pow_mul] at hb
  have hc := hb.trans (mul_le_mul_of_nonneg_left (real_bound hq hu) (by positivity))
  dsimp only
  rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin,Finset.prod_pow,
    mul_pow,mul_pow,mul_assoc,mul_assoc]
  exact mul_le_mul_of_nonneg_left hc (by positivity)

lemma tolerance {H b : ℕ} (hb : 2*H+n+4 ≤ b) :
    4*((2:ℝ)^n)^2*4*((2^b)⁻¹^2) ≤ ((Reduce.radiusSq H).val : ℝ) := by
  have ha : (2:ℝ)^(n+2)*2^(2*H+2) ≤ 2^b := by
    rw [← pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have hc := pow_le_pow_left₀ (by positivity) ha 2
  simp only [Reduce.radiusSq,Reduce.slack,Cell.mul_val,Cell.div_val,Cell.natural,Cell.read,
    Nat.cast_one,Nat.cast_pow,Nat.cast_ofNat,one_div,Rat.cast_inv,Rat.cast_pow,
    Rat.cast_ofNat,← sq,inv_pow]
  rw [mul_inv_le_iff₀ (by positivity),inv_mul_eq_div,le_div_iff₀ (by positivity)]
  rw [pow_add (2:ℝ) n] at hc
  convert hc using 1
  ring

lemma narrow_column {E : State n} {H b : ℕ} (hq : (realMat E.Q).PosDef)
    (hb : 2*H+n+4 ≤ b)
    (hd : (realMat E.Q).det < (((2:ℝ)^b)⁻¹^2)^n)
    (hu : IsUnit U.det) (hp : ProductBound (change (build E.Q).1 U)) :
    ∃ j, Reduce.Narrow E H (column U j) := by
  rw [build_eq hq] at hp
  by_contra! h
  let D := change (factorMap E.Q) U
  have hl (j : Fin n) : ((Reduce.radiusSq H).val : ℝ) ≤ 4*(len D j)^2 := by
    have he : (quad E (column U j)).val ≤ 4 * square D j := by
      rw [quad_eq]
      exact dominate hq _
    rw [← square_spec]
    exact_mod_cast (le_of_not_ge (h j)).trans he
  have hx := Finset.prod_le_prod (s:=Finset.univ)
    (fun i _ => show (0:ℝ) ≤ (Reduce.radiusSq H).val by
      rw [Reduce.radiusSq,Cell.mul_val,Rat.cast_mul]; exact mul_self_nonneg _)
    (fun i _ => hl i)
  rw [Finset.prod_const,Finset.card_univ,Fintype.card_fin] at hx
  have hy := (hx.trans (product_le hq hu hp)).trans_lt (mul_lt_mul_of_pos_left hd (by positivity))
  rw [← mul_pow] at hy
  exact hy.not_ge (pow_le_pow_left₀ (by positivity) (tolerance hb) _)

end EllipsoidCut.Grid.ShapePanel
