/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap01.section_1_5.ch1_sec1_5_2_remark_1_13.Many.Loop

/-! Row denominators are representation data. The returned integral column
instructions are interpreted on the unscaled rational input itself. -/
namespace ColumnProgram
open Matrix GeneralHermite Finset EncodingSize
variable {m n : ℕ}

def den (v : Fin n → ℚ) := ∏ j, (v j).den

lemma den_pos (v : Fin n → ℚ) : 0 < den v := prod_pos fun i _ => (v i).den_pos

lemma partial_bits (v : Fin n → ℚ) (s : Finset (Fin n)) :
    (∏ i ∈ s, (v i).den).size ≤ (∑ i ∈ s, rational (v i)) + 1 := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi,Finset.sum_insert hi]
    apply (RowHermite.mul_bits ..).trans
    unfold rational at *
    omega

lemma den_bits (A : Mat m n) (i : Fin m) :
    (den (A i)).size ≤ rationalMatrix A+1 :=
  (partial_bits (A i) univ).trans (Nat.add_le_add_right (ChapterOneCheck.row A i) 1)

def raw (A : Mat m n) : Tab m n :=
  fun i j => ((den (A i) / (A i j).den : ℕ) : ℤ) * (A i j).num

lemma raw_eq (A : Mat m n) (i j) : (raw A i j : ℚ) = (den (A i) : ℚ) * A i j := by
  have h : (A i j).den ∣ den (A i) :=
    dvd_prod_of_mem (fun k => (A i k).den) (mem_univ j)
  simp only [raw,Int.cast_mul,Int.cast_natCast,← Rat.den_mul_eq_num,← mul_assoc,
    ← Nat.cast_mul,Nat.div_mul_cancel h]

lemma raw_full (A : Mat m n) : (rat (raw A)).rank = A.rank := by
  have e : rat (raw A) = diagonal (fun i => (den (A i) : ℚ)) * A := by
    ext i j
    rw [diagonal_mul]
    exact raw_eq A i j
  rw [e]
  apply rank_mul_eq_right_of_isUnit_det
  rw [det_diagonal,isUnit_iff_ne_zero]
  exact prod_ne_zero_iff.mpr (fun i _ => by exact_mod_cast (den_pos (A i)).ne')

def size (A : Mat m n) := 2*rationalMatrix A + 2

lemma raw_bits (A : Mat m n) : Small (raw A) (size A) := by
  intro i j
  have a := den_bits A i
  have b := (ChapterOneCheck.entry (A i) j).trans (ChapterOneCheck.row A i)
  have c := Nat.size_le_size (Nat.div_le_self (den (A i)) (A i j).den)
  have t : (raw A i j).natAbs.size ≤ size A := by
    simp only [raw,Int.natAbs_mul,Int.natAbs_natCast]
    apply (RowHermite.mul_bits ..).trans
    unfold size
    unfold rational at b
    omega
  have e := (Nat.size_le.mp t).le
  rw [← Int.natCast_natAbs]
  exact_mod_cast e

def applyTo (A : Mat m n) (l : List (Op n)) :=
  (l.map Op.mat).foldl (fun B E => B * E.map (Int.castRingHom ℚ)) A

lemma apply_eq (A : Mat m n) (l : List (Op n)) :
    applyTo A l = A * ((l.map Op.mat).foldl (· * ·) 1).map (Int.castRingHom ℚ) := by
  have fold (t : List (Tab n n)) (P : Tab n n) :
      t.foldl (fun B E => B * E.map (Int.castRingHom ℚ)) (A * P.map (Int.castRingHom ℚ)) =
        A * (t.foldl (· * ·) P).map (Int.castRingHom ℚ) := by
    induction t generalizing P with
    | nil => rfl
    | cons E t ih =>
      simp only [List.foldl_cons]
      simpa only [Matrix.mul_assoc, Matrix.map_mul] using ih (P * E)
  simpa [applyTo] using fold (l.map Op.mat) 1

lemma scale_play (A : Mat m n) (l : List (Op n)) (i j) :
    (play (raw A) l i j : ℚ) = (den (A i) : ℚ) * applyTo A l i j := by
  rw [play_mul,apply_eq,Matrix.mul_apply,Matrix.mul_apply,Finset.mul_sum]
  simp only [Int.cast_sum,Int.cast_mul,raw_eq,Matrix.map_apply,Int.coe_castRingHom,mul_assoc]

lemma scale_form (h : m ≤ n) (A : Mat m n) (l : List (Op n)) (f : Form h (play (raw A) l) n) :
    (applyTo A l).IsColumnHermiteNormalForm := by
  have eq : n = m+(n-m) := by omega
  have hp (i : Fin m) : 0 < (den (A i) : ℚ) := by exact_mod_cast den_pos (A i)
  have up (i : Fin m) (j : Fin n) (g : i.val < j.val) : applyTo A l i j = 0 := by
    apply (mul_eq_zero.mp _).resolve_left (hp i).ne'
    rw [← scale_play,(f.1 i (i.isLt.trans_le h)).2 j g j.isLt,Int.cast_zero]
  refine ⟨n-m,eq,?_,?_,?_,?_⟩
  · ext i j
    exact up i ((finCongr eq).symm (finSumFinEquiv (Sum.inr j)))
      (by change i.val < m+j.val; omega)
  · intro i j e; exact up i (j.castLE h) e
  · intro i
    change 0 < applyTo A l i (i.castLE h)
    apply (mul_lt_mul_iff_right₀ (hp i)).mp
    rw [mul_zero,← scale_play]
    exact_mod_cast (f.1 i (i.isLt.trans_le h)).1
  · intro i j e
    change 0 ≤ applyTo A l i (j.castLE h) ∧ applyTo A l i (j.castLE h) < applyTo A l i (i.castLE h)
    obtain ⟨a,b⟩ := f.2 i (i.isLt.trans_le h) (j.castLE h) e
    constructor
    · apply (mul_le_mul_iff_right₀ (hp i)).mp
      rw [mul_zero,← scale_play]; exact_mod_cast a
    · apply (mul_lt_mul_iff_right₀ (hp i)).mp
      rw [← scale_play,← scale_play]; exact_mod_cast b

end ColumnProgram
