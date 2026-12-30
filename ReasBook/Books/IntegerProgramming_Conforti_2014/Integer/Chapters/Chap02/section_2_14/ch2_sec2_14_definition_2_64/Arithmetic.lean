/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap02.section_2_14.ch2_sec2_14_definition_2_64
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap01.section_1_3.ch1_sec1_3_1_definition_1_12
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap01.section_1_3.ch1_sec1_3_2_definition_1_18.PolynomialTime

/-! Exercise 2.33. Evaluate the actual penalty by signed binary scans.
The result of each arithmetic operation is paired with accumulated work.
Bounds are on these pairs, not on a formula evaluated after the fact. -/
namespace Penalty233
open EncodingSize PenalizedQuadraticRelaxation

structure Word where
  val : ℤ
  ticks : ℕ
  deriving Repr

def read (z : ℤ) : Word := ⟨z,integer z⟩
def magnitude (z : ℤ) : Word := ⟨|z|,integer z⟩
def plus (x y : Word) : Word :=
  let w := integer x.val + integer y.val + 2
  ⟨x.val+y.val,x.ticks+y.ticks+6*w⟩
def times (x y : Word) : Word :=
  let w := integer x.val + integer y.val + 2
  ⟨x.val*y.val,x.ticks+y.ticks+8*w^2⟩

def cell (b : ℕ) := 8*(b+2)^2

structure Paid (x : Word) (b : ℕ) : Prop where
  fits : integer x.val ≤ b
  time : x.ticks ≤ b*cell b

lemma cell_mono : Monotone cell := by
  intro x y h; unfold cell; gcongr

lemma Paid.mono {x : Word} {a b : ℕ} (h : Paid x a) (e : a ≤ b) : Paid x b :=
  ⟨h.fits.trans e,h.time.trans (Nat.mul_le_mul e (cell_mono e))⟩

lemma read_paid (x : ℤ) : Paid (read x) (integer x) :=
  ⟨le_rfl,Nat.le_mul_of_pos_right _ (by unfold cell; positivity)⟩

lemma magnitude_paid (x : ℤ) : Paid (magnitude x) (integer x) :=
  ⟨by by_cases h : 0 ≤ x; · simp [magnitude,abs_of_nonneg h]
      · simp [magnitude,abs_of_neg (lt_of_not_ge h)],(read_paid x).time⟩

lemma plus_bits (x y : ℤ) : integer (x+y) ≤ integer x + integer y := by
  let k := x.natAbs.size+y.natAbs.size
  have hx : x.natAbs < 2^k := Nat.size_le.mp (Nat.le_add_right ..)
  have hy : y.natAbs < 2^k := Nat.size_le.mp (Nat.le_add_left ..)
  have he : (x+y).natAbs.size ≤ k+1 := by
    rw [Nat.size_le,pow_succ]
    have := Int.natAbs_add_le x y
    omega
  unfold k at he
  unfold integer
  omega

lemma times_bits (x y : ℤ) : integer (x*y) ≤ integer x + integer y := by
  have e : (x*y).natAbs.size ≤ x.natAbs.size + y.natAbs.size := by
    rw [Int.natAbs_mul,Nat.size_le,pow_add]
    exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.lt_size_self _).le)
      (Nat.mul_lt_mul_of_pos_left (Nat.lt_size_self _) (by positivity))
  unfold integer; omega

variable {x y : Word} {a b : ℕ}

lemma joint (h : Paid x a) (k : Paid y b) {z : ℕ} (e : z ≤ cell (a+b+1)) :
    x.ticks + y.ticks + z ≤ (a+b+1)*cell (a+b+1) := by
  rw [Nat.succ_mul,Nat.add_mul]
  exact Nat.add_le_add (Nat.add_le_add
    (h.time.trans (Nat.mul_le_mul_left _ (cell_mono (by omega))))
    (k.time.trans (Nat.mul_le_mul_left _ (cell_mono (by omega))))) e

lemma Paid.plus (h : Paid x a) (k : Paid y b) : Paid (Penalty233.plus x y) (a+b+1) := by
  have hw := Nat.add_le_add h.fits k.fits
  refine ⟨(plus_bits ..).trans (hw.trans (Nat.le_succ _)),joint h k ?_⟩
  unfold cell
  nlinarith

lemma Paid.times (h : Paid x a) (k : Paid y b) : Paid (Penalty233.times x y) (a+b+1) := by
  have hw := Nat.add_le_add h.fits k.fits
  refine ⟨(times_bits ..).trans (hw.trans (Nat.le_succ _)),joint h k ?_⟩
  unfold cell
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)

def total {n} (v : Fin n → Word) := (List.ofFn v).foldr plus (read 0)

lemma total_spec {n} (v : Fin n → Word) : (total v).val = ∑ j, (v j).val := by
  have aux (l : List Word) : (l.foldr plus (read 0)).val = (l.map Word.val).sum := by
    induction l with
    | nil => rfl
    | cons i l ih => simp [plus,ih]
  simp only [total,aux,List.map_ofFn,List.sum_ofFn,Function.comp_apply]

lemma total_paid {n} (v : Fin n → Word) (w : Fin n → ℕ) (h : ∀ i, Paid (v i) (w i)) :
    Paid (total v) ((∑ i, w i)+n+1) := by
  have aux (l : List (Fin n)) :
      Paid ((l.map v).foldr plus (read 0)) ((l.map w).sum+l.length+1) := by
    induction l with
    | nil => exact read_paid 0
    | cons i l ih =>
      simp only [List.map_cons,List.sum_cons,List.length_cons,List.foldr_cons]
      exact ((h i).plus ih).mono (by omega)
  simpa [total,List.finRange,List.map_ofFn,List.sum_ofFn,Function.comp_def] using
    aux (List.finRange n)

variable {m n : ℕ}

def matBits (A : Matrix (Fin m) (Fin n) ℤ) := ∑ i, integerVector (A i)
def bits (A : Matrix (Fin m) (Fin n) ℤ) (b : Fin m → ℤ) (c : Fin n → ℤ) :=
  m.size+n.size+2+matBits A+integerVector b+integerVector c

def rowMass (v : Fin n → ℤ) := total (fun j => magnitude (v j))
def compute (A : Matrix (Fin m) (Fin n) ℤ) (c : Fin n → ℤ) :=
  let a := total (fun i => rowMass (A i))
  times (times (read 2) (plus (read 1) a)) (plus (read 1) (rowMass c))

lemma computes (A : Matrix (Fin m) (Fin n) ℤ) (c : Fin n → ℤ) :
    (compute A c).val = coefficient A c := by
  simp only [compute,times,plus,read,rowMass,total_spec,magnitude,coefficient,scale,mass]

lemma row_paid (v : Fin n → ℤ) : Paid (rowMass v) (integerVector v+n+1) :=
  total_paid _ (fun j => integer (v j)) (fun _ => magnitude_paid _)

lemma dim (v : Fin n → ℤ) : n ≤ integerVector v := by
  simpa using (Finset.sum_le_sum (s := Finset.univ) (f := fun _ : Fin n => 1)
    (g := fun i => integer (v i)) (fun i _ => by simp))

lemma table (A : Matrix (Fin m) (Fin n) ℤ) : m*n ≤ matBits A := by
  simpa [matBits] using (Finset.sum_le_sum (s := Finset.univ) (f := fun _ : Fin m => n)
    (g := fun i => integerVector (A i)) (fun i _ => dim (A i)))

def budget (l : ℕ) := 4*l+18

theorem compute_paid (A : Matrix (Fin m) (Fin n) ℤ) (b : Fin m → ℤ) (c : Fin n → ℤ) :
    Paid (compute A c) (budget (bits A b c)) := by
  have h := total_paid (fun i => rowMass (A i)) (fun i => integerVector (A i)+n+1)
    (fun i => row_paid _)
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib] at h
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,mul_one] at h
  apply (((read_paid 2).times ((read_paid 1).plus h)).times ((read_paid 1).plus (row_paid c))).mono
  rw [show integer 2 = 3 by decide,show integer 1 = 2 by decide]
  have hmn := table A
  have := dim b
  have := dim c
  unfold bits budget
  unfold matBits at *
  omega

end Penalty233
