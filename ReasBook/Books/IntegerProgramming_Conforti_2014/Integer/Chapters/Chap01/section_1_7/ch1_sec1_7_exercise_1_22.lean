/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import Mathlib
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap01.section_1_5.ch1_sec1_5_2_theorem_1_10

/-! Exercise 1.22. Compare the two Hermite forms one row at a time.
Once earlier rows agree, their pivots force the corresponding rows of
each change-of-basis matrix to be rows of the identity. In the next row,
the diagonal entries are positive integer multiples of each other, and
the remaining entries are congruent reduced representatives. -/
open Matrix

namespace Exercise1_22

variable {m n : ℕ} {B C : Matrix (Fin m) (Fin n) ℚ}
  {U V : Matrix (Fin n) (Fin n) ℤ}

private lemma row_shape (h : m ≤ n) (hB : B.IsColumnHermiteNormalForm) (i : Fin m) :
    0 < B i (i.castLE h) ∧
    (∀ j : Fin n, i.val < j.val → B i j = 0) ∧
    (∀ j : Fin n, j.val < i.val → 0 ≤ B i j ∧ B i j < B i (i.castLE h)) := by
  obtain ⟨r, rfl, hz, ht, hp, hr⟩ := hB
  refine ⟨hp i, ?_, ?_⟩
  · intro j hj
    by_cases hjm : j.val < m
    · exact ht (i := i) (j := ⟨j.val, hjm⟩) (show i < ⟨j.val, hjm⟩ from hj)
    · let t : Fin r := ⟨j.val - m, by omega⟩
      have he : j = Fin.natAdd m t := by
        apply Fin.ext
        change j.val = m + (j.val - m)
        omega
      rw [he]
      exact congrArg (fun M => M i t) hz
  · intro j hj
    exact hr i ⟨j.val, by omega⟩ hj

private lemma row_step (h : m ≤ n) (hB : B.IsColumnHermiteNormalForm)
    (hu : B * U.map (Int.castRingHom ℚ) = C) (i : Fin m)
    (ih : ∀ k : Fin m, k < i → ∀ j, U (k.castLE h) j = (1 : Matrix (Fin n) (Fin n) ℤ) (k.castLE h) j)
    (j : Fin n) :
    C i j = B i j + B i (i.castLE h) *
      ((U (i.castLE h) j : ℚ) - ((1 : Matrix (Fin n) (Fin n) ℤ) (i.castLE h) j : ℚ)) := by
  let I : Matrix (Fin n) (Fin n) ℤ := 1
  have aux : C i j - B i j = ∑ k : Fin n, B i k * ((U k j : ℚ) - (I k j : ℚ)) := by
    rw [← hu]
    simp only [mul_sub, Finset.sum_sub_distrib, Matrix.mul_apply, Matrix.map_apply,
      Int.coe_castRingHom, I, Matrix.one_apply]
    simp
  rw [Finset.sum_eq_single (i.castLE h)] at aux
  · exact sub_eq_iff_eq_add'.mp aux
  · intro k _ hk
    rcases lt_or_gt_of_ne hk with hl|hr
    · have hki : k.val < i.val := hl
      rw [show U k j = I k j from ih ⟨k.val, by omega⟩ hki j, sub_self, mul_zero]
    · rw [(row_shape h hB i).2.1 k hr, zero_mul]
  · simp

private lemma multiple (x y : ℚ) (u : ℤ) (hx : 0 < x) (hy : 0 < y)
    (e : y = x + x * ((u:ℚ) - 1)) : x ≤ y := by
  have hp : 0 < u := by
    by_contra! hu
    have h' : (u : ℚ) ≤ 0 := by exact_mod_cast hu
    nlinarith
  have h' : (1:ℚ) ≤ u := by exact_mod_cast (show 1 ≤ u by omega)
  nlinarith

private lemma reduced (x y d : ℚ) (u : ℤ)
    (hx : 0 ≤ x ∧ x < d) (hy : 0 ≤ y ∧ y < d) (e : y = x + d * u) : x = y := by
  rcases lt_trichotomy u 0 with hn|hz|hp
  · have h' : (u : ℚ) ≤ -1 := by exact_mod_cast (show u ≤ -1 by omega)
    nlinarith [hx.1, hx.2, hy.1]
  · simpa [hz] using e.symm
  · have h' : (1:ℚ) ≤ u := by exact_mod_cast (show 1 ≤ u by omega)
    nlinarith [hy.1, hy.2, hx.1]

theorem equal_of_two_changes (hB : B.IsColumnHermiteNormalForm)
    (hC : C.IsColumnHermiteNormalForm) (hu : B * U.map (Int.castRingHom ℚ) = C)
    (hv : C * V.map (Int.castRingHom ℚ) = B) : B = C := by
  let h := hB.shape
  let I : Matrix (Fin n) (Fin n) ℤ := 1
  have rows (i : Fin m) : (∀ j, B i j = C i j) ∧
      (∀ j, U (i.castLE h) j = I (i.castLE h) j) ∧
      (∀ j, V (i.castLE h) j = I (i.castLE h) j) := by
    induction i using WellFoundedLT.induction with
    | ind i ih =>
      have e := row_step h hB hu i (fun k hk => (ih k hk).2.1)
      have f := row_step h hC hv i (fun k hk => (ih k hk).2.2)
      let t := i.castLE h
      obtain ⟨pb, zb, rb⟩ := row_shape h hB i
      obtain ⟨pc, zc, rc⟩ := row_shape h hC i
      have diag : B i t = C i t := by
        exact le_antisymm
          (multiple _ _ (U t t) pb pc (by simpa [t] using e t))
          (multiple _ _ (V t t) pc pb (by simpa [t] using f t))
      have eq (j : Fin n) : B i j = C i j := by
        rcases lt_trichotomy j t with hl|he|hr
        · have r := rc j hl
          rw [← show B i (i.castLE h) = C i (i.castLE h) from diag] at r
          exact reduced _ _ _ (U t j) (rb j hl) r
            (by simpa [Matrix.one_apply, show i.castLE h ≠ j from hl.ne'] using e j)
        · exact he.symm ▸ diag
        · exact (zb j hr).trans (zc j hr).symm
      refine ⟨eq, ?_, ?_⟩
      · intro j
        have he := e j
        rw [eq j] at he
        have hzero := (mul_eq_zero.mp (show B i (i.castLE h) *
            ((U (i.castLE h) j : ℚ) - (I (i.castLE h) j : ℚ)) = 0 by
              unfold I; linarith)).resolve_left pb.ne'
        exact_mod_cast sub_eq_zero.mp hzero
      · intro j
        have he := f j
        rw [← eq j] at he
        have hzero := (mul_eq_zero.mp (show C i (i.castLE h) *
            ((V (i.castLE h) j : ℚ) - (I (i.castLE h) j : ℚ)) = 0 by
              unfold I; linarith)).resolve_left pc.ne'
        exact_mod_cast sub_eq_zero.mp hzero
  exact Matrix.ext fun i j => (rows i).1 j

def Reach (A B : Matrix (Fin m) (Fin n) ℚ) : Prop :=
  ∃ ops : List (Matrix (Fin n) (Fin n) ℤ),
    (∀ E ∈ ops, E.IsElementaryUnimodularColumnMatrix) ∧
    B = A * (ops.foldl (· * ·) 1).map (Int.castRingHom ℚ)

lemma change {A : Matrix (Fin m) (Fin n) ℚ} (hb : Reach A B) (hc : Reach A C) :
    ∃ W : Matrix (Fin n) (Fin n) ℤ, B * W.map (Int.castRingHom ℚ) = C := by
  obtain ⟨s, hs, rfl⟩ := hb
  obtain ⟨t, _, rfl⟩ := hc
  let P := s.foldl (· * ·) 1
  have hp := (Matrix.isUnit_det_iff_column_product P).mpr ⟨s, hs, rfl⟩
  obtain ⟨Q, hq, _⟩ := (Matrix.isUnit_det_iff_exists_int_inverse P).mp hp
  refine ⟨Q * t.foldl (· * ·) 1, ?_⟩
  rw [Matrix.mul_assoc, ← Matrix.map_mul, ← Matrix.mul_assoc, hq, Matrix.one_mul]

theorem exercise_1_22 (A : Matrix (Fin m) (Fin n) ℚ) (hA : A.rank = m) :
    ∃! B, Reach A B ∧ B.IsColumnHermiteNormalForm := by
  obtain ⟨P, hp, hn⟩ := Matrix.exists_unimodular_columnHermiteNormalForm_of_rank_eq A hA
  obtain ⟨s, hs, rfl⟩ := (Matrix.isUnit_det_iff_column_product P).mp hp
  have hr : Reach A (A * (s.foldl (· * ·) 1).map (Int.castRingHom ℚ)) := ⟨s, hs, rfl⟩
  refine ⟨_, ⟨hr, hn⟩, ?_⟩
  rintro C ⟨hc, hcn⟩
  obtain ⟨U, hu⟩ := change hc hr
  obtain ⟨V, hv⟩ := change hr hc
  exact equal_of_two_changes hcn hn hu hv

end Exercise1_22
