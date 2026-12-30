/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap07.section_7_5.ch7_sec7_5_theorem_7_22.Constants.Denominator

/-! Numerical active-basis bounds following Exercise 1.9 and Theorem 3.38.
Retaining a separate denominator estimate is useful in the projective section. -/
namespace Explicit722.Constants
open EllipsoidCut EllipsoidCut.Grid EncodingSize Matrix
open scoped Matrix
variable {m n d L : ℕ}

lemma determinant (M : Matrix (Fin n) (Fin n) ℤ)
    (hm : ∀ i j, (M i j).natAbs ≤ 2^L) :
    M.det.natAbs ≤ 2^(n*(n-1+L)) := by
  have h : ∀ i j, (AbsoluteValue.abs (M i j) : ℤ) ≤ ((2 ^ L : ℕ) : ℤ) := by
    intro i j
    change |M i j| ≤ _
    rw [Int.abs_eq_natAbs]
    exact_mod_cast hm i j
  have hd : M.det.natAbs ≤ n.factorial * (2^L)^n := by
    have e : (M.det.natAbs:ℤ) ≤ ((n.factorial * (2^L)^n : ℕ):ℤ) := by
      simpa [nsmul_eq_mul] using (Matrix.det_le h)
    exact_mod_cast e
  have hn : n ≤ 2^(n-1) := by
    cases n with
    | zero => simp
    | succ k => exact Nat.lt_two_pow_self
  refine hd.trans ((Nat.mul_le_mul_right _ ((Nat.factorial_le_pow n).trans
    (Nat.pow_le_pow_left hn n))).trans_eq ?_)
  rw [← pow_mul,← pow_mul,← pow_add,Nat.mul_comm n,Nat.add_mul]

lemma ratio {a b : ℤ} {k : ℕ} (hb : b ≠ 0)
    (ha : a.natAbs ≤ 2^k) (hd : b.natAbs ≤ 2^k) :
    rational (Rat.divInt a b) ≤ 2*k+3 ∧ (Rat.divInt a b).den ≤ 2^k := by
  have upper (z : ℕ) (hz : z ≤ 2^k) : z.size ≤ k+1 :=
    (Nat.size_le_size hz).trans_eq Nat.size_pow
  have u : (Rat.divInt a b).den ≤ b.natAbs := by
    simpa using Int.natAbs_le_of_dvd_ne_zero (Rat.den_dvd a b) hb
  refine ⟨?_,u.trans hd⟩
  have v : (Rat.divInt a b).num.natAbs ≤ a.natAbs := by
    by_cases h : a = 0
    · rw [(Rat.divInt_eq_zero hb).mpr h]; simp
    · exact Int.natAbs_le_of_dvd_ne_zero (Rat.num_dvd a hb) h
  rw [rational_eq]
  have := upper _ (v.trans ha)
  have := upper _ (u.trans hd)
  omega

lemma vertex {A : Matrix (Fin m) (Fin n) ℚ} {b : Fin m → ℚ}
    (h : Integral d L A b) (hd : 0 < d) {x : V n}
    (hx : x ∈ (rational_matrix_polyhedron A b).extremePoints ℝ) :
    n ≤ m ∧ ∃ v : Vec n, x = FixedQuery.realVec v ∧ ∀ j,
      rational (v j) ≤ 2*(n*(n-1+L))+3 ∧ (v j).den ≤ 2^(n*(n-1+L)) := by
  obtain ⟨I,hi,hli⟩ := (mem_extremePoints_iff_exists_active_linearlyIndependent_rows
    (A.map (Rat.castHom ℝ)) (fun i => (b i:ℝ)) (mem_extremePoints_iff_left.mp hx).1).mp hx
  have hinj : Function.Injective I := fun i j he => hli.injective (by simp [he])
  refine ⟨by simpa using Fintype.card_le_of_injective I hinj,?_⟩
  choose z hz hw using fun i j => h.1 (I i) j
  choose y hy hyw using fun i => h.2 (I i)
  let Z : Matrix (Fin n) (Fin n) ℤ := Matrix.of z
  let D : M n := Z.map (Int.castRingHom ℝ)
  let B : M n := Matrix.of fun i => (A.map (Rat.castHom ℝ)) (I i)
  have he : D = (d:ℝ) • B := by
    ext i j
    exact hz i j
  have hn : B.det ≠ 0 := by
    have hB : LinearIndependent ℝ B.row := hli
    exact ((Matrix.isUnit_iff_isUnit_det B).mp
      (Matrix.linearIndependent_rows_iff_isUnit.mp hB)).ne_zero
  have hn' : D.det ≠ 0 := by rw [he,det_smul]; positivity
  have hc : (Z.det:ℝ) = D.det := (Int.castRingHom ℝ).map_det Z
  have hnz : Z.det ≠ 0 := by exact_mod_cast (show (Z.det:ℝ) ≠ 0 by rwa [hc])
  have hsys : D *ᵥ x = fun i => (y i:ℝ) := by
    rw [he,smul_mulVec]
    funext i
    change (d:ℝ)*((A.map (Rat.castHom ℝ)) *ᵥ x) (I i) = _
    rw [hi i,hy]
  let v : Vec n := fun j => Rat.divInt (Z.updateCol j y).det Z.det
  refine ⟨v,?_,?_⟩
  · funext j
    have hD : D.cramer (D *ᵥ x) = D.det • x := by
      rw [cramer_eq_adjugate_mulVec,mulVec_mulVec,adjugate_mul,smul_mulVec,one_mulVec]
    rw [hsys] at hD
    have e : ((Z.updateCol j y).det:ℝ) = D.det * x j := by
      have hmap : (Z.updateCol j y).map (Int.castRingHom ℝ) =
          D.updateCol j (fun i => (y i:ℝ)) := by
        ext i k
        by_cases ht : k = j
        · subst k; simp
        · rw [Matrix.map_apply,updateCol_ne ht,updateCol_ne ht]; rfl
      have hcast : ((Z.updateCol j y).det:ℝ) =
          ((Z.updateCol j y).map (Int.castRingHom ℝ)).det :=
        (Int.castRingHom ℝ).map_det _
      rw [hcast,hmap]
      exact congrFun hD j
    simp only [FixedQuery.realVec,v,Rat.cast_divInt,e,hc]
    exact ((div_eq_iff hn').mpr (mul_comm _ _)).symm
  · intro j
    refine ratio hnz (determinant _ ?_) (determinant Z hw)
    intro i k
    by_cases ht : k = j
    · subst k; simpa using hyw i
    · rw [updateCol_ne ht]
      exact hw i k

end Explicit722.Constants
