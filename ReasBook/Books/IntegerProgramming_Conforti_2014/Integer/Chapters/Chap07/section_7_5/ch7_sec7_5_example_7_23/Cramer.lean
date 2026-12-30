/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap07.section_7_5.ch7_sec7_5_example_7_23.Interior

/-! A numerical specialization of the vertex estimate of Theorem 3.38.
This fixes the constants in the ellipsoid program without adding any
parameters to a graph instance. Only the proof uses active rows. -/
namespace Subtour723.PhaseI
open EncodingSize EllipsoidCut EllipsoidCut.Grid
open scoped Matrix
variable {d k : ℕ}

private def D := Nat.factorial 16
private def scale (q : ℚ) : ℤ := q.num * (↑(D / q.den) : ℤ)

private lemma clear (q : ℚ) (h : rational q ≤ 4) :
    (scale q : ℝ) = D * (q:ℝ) ∧ (scale q).natAbs ≤ 2^64 := by
  rw [rational_eq] at h
  have hd : q.den ≤ 16 := (Nat.size_le.mp (show q.den.size ≤ 4 by omega)).le
  have hn : q.num.natAbs ≤ 16 := (Nat.size_le.mp (show q.num.natAbs.size ≤ 4 by omega)).le
  have he : D / q.den * q.den = D := Nat.div_mul_cancel (Nat.dvd_factorial q.den_pos hd)
  constructor
  · rw [Rat.cast_def,scale,Int.cast_mul,Int.cast_natCast,← mul_div_assoc]
    have hp : (q.den : ℝ) ≠ 0 := by exact_mod_cast q.den_ne_zero
    rw [eq_div_iff hp,mul_assoc,← Nat.cast_mul,he,mul_comm]
  · rw [scale,Int.natAbs_mul,Int.natAbs_natCast]
    exact (Nat.mul_le_mul hn (Nat.div_le_self _ _)).trans (by unfold D; decide)

private lemma det_bound (Z : Matrix (Fin d) (Fin d) ℤ)
    (h : ∀ i j, (Z i j).natAbs ≤ 2^64) :
    Z.det.natAbs.size ≤ d*d + 64*d + 1 := by
  have hu (i j) : (AbsoluteValue.abs (Z i j) : ℤ) ≤ ((2^64 : ℕ) : ℤ) := by
    change |Z i j| ≤ _
    rw [Int.abs_eq_natAbs]
    exact_mod_cast h i j
  have ht := Matrix.det_le (A:=Z) (abv:=(AbsoluteValue.abs : AbsoluteValue ℤ ℤ))
    (x:=((2^64 : ℕ) : ℤ)) hu
  have hb : Z.det.natAbs ≤ d.factorial * (2^64)^d := by
    have ha : (Z.det.natAbs : ℤ) ≤ ((d.factorial * (2^64)^d : ℕ) : ℤ) := by
      simpa [Fintype.card_fin,nsmul_eq_mul,Int.natCast_natAbs] using ht
    exact_mod_cast ha
  apply Nat.size_le.mpr
  calc
    _ ≤ d.factorial * (2^64)^d := hb
    _ ≤ (2^d)^d * (2^64)^d :=
      Nat.mul_le_mul_right _ ((Nat.factorial_le_pow d).trans (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _))
    _ = 2^(d*d+64*d) := by rw [← pow_mul,← pow_mul,← pow_add]
    _ < _ := Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _)

private lemma quotient_bound (a b : ℤ) (hb : b ≠ 0) :
    rational (Rat.divInt a b) ≤ a.natAbs.size + b.natAbs.size + 1 := by
  by_cases ha : a = 0
  · rw [(Rat.divInt_eq_zero hb).mpr ha]
    have := Nat.size_pos.mpr (Int.natAbs_pos.mpr hb)
    exact (show rational 0 = 2 by decide).trans_le (by omega)
  have hn := Nat.size_le_size (Int.natAbs_le_of_dvd_ne_zero (Rat.num_dvd a hb) ha)
  have hd : (Rat.divInt a b).den ≤ b.natAbs := by
    simpa using Int.natAbs_le_of_dvd_ne_zero (Rat.den_dvd a b) hb
  exact Nat.add_le_add (Nat.add_le_add hn (Nat.size_le_size hd)) le_rfl

private lemma det_cast (Z : Matrix (Fin d) (Fin d) ℤ) :
    (Z.det:ℝ) = (Z.map (Int.castRingHom ℝ)).det :=
  (Int.castRingHom ℝ).map_det Z

lemma small_solution (A : Matrix (Fin d) (Fin d) ℚ) (b : Vec d)
    (ha : ∀ i j, rational (A i j) ≤ 4) (hb : ∀ i, rational (b i) ≤ 4)
    (hu : IsUnit (A.map (Rat.castHom ℝ))) (x : EllipsoidCut.V d)
    (hx : (A.map (Rat.castHom ℝ)) *ᵥ x = FixedQuery.realVec b) :
    ∃ v : Vec d, x = FixedQuery.realVec v ∧ rationalVector v ≤ major 255 3 d := by
  let Z := A.map scale
  let u := scale ∘ b
  let M := Z.map (Int.castRingHom ℝ)
  let w := (Int.castRingHom ℝ) ∘ u
  have hm : M = (D:ℝ) • (A.map (Rat.castHom ℝ)) := by
    ext i j
    exact (clear _ (ha i j)).1
  have hw : w = (D:ℝ) • FixedQuery.realVec b := by
    funext i
    exact (clear _ (hb i)).1
  have he : M *ᵥ x = w := by rw [hm,Matrix.smul_mulVec,hx,hw]
  have hd : M.det ≠ 0 := by
    rw [hm,Matrix.det_smul]
    exact mul_ne_zero (pow_ne_zero _ (by exact_mod_cast (Nat.factorial_pos 16).ne'))
      ((Matrix.isUnit_iff_isUnit_det _).mp hu).ne_zero
  have hz : Z.det ≠ 0 := by
    intro h
    apply hd
    change (Z.map (Int.castRingHom ℝ)).det = _
    rw [← det_cast,h,Int.cast_zero]
  have hinj := Matrix.mulVec_injective_iff_isUnit.mpr
    ((Matrix.isUnit_iff_isUnit_det M).mpr (isUnit_iff_ne_zero.mpr hd))
  have eq : M.det • x = M.cramer w := by
    apply hinj
    rw [Matrix.mulVec_smul,he,Matrix.mulVec_cramer]
  let v : Vec d := fun i => Rat.divInt (Z.updateCol i u).det Z.det
  refine ⟨v,?_,?_⟩
  · funext i
    have hi := congrFun eq i
    rw [Pi.smul_apply,smul_eq_mul,Matrix.cramer_apply] at hi
    simp only [FixedQuery.realVec,v,Rat.divInt_eq_div,Rat.cast_div,Rat.cast_intCast,
      det_cast,Matrix.map_updateCol]
    exact (eq_div_iff hd).mpr ((mul_comm _ _).trans hi)
  · have hZ (i j) : (Z i j).natAbs ≤ 2^64 := (clear _ (ha i j)).2
    have hU (p i j) : (Z.updateCol p u i j).natAbs ≤ 2^64 := by
      by_cases e : j = p
      · subst j
        rw [Matrix.updateCol_self]
        exact (clear _ (hb i)).2
      · rw [Matrix.updateCol_ne e]
        exact hZ _ _
    have hv (i) : rational (v i) ≤ (d*d+64*d+1) + (d*d+64*d+1) + 1 :=
      (quotient_bound _ _ hz).trans (Nat.add_le_add
        (Nat.add_le_add (det_bound _ (hU i)) (det_bound _ hZ)) le_rfl)
    apply (Finset.sum_le_sum (s:=Finset.univ) (fun i _ => hv i)).trans
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,major]
    nlinarith [Nat.zero_le (d^3)]

end Subtour723.PhaseI
