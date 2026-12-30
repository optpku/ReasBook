/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap02.section_2_14.ch2_sec2_14_definition_2_64.Arithmetic

/-! Dense QP data: maximize xᵀQx + linearᵀx with explicit A, rhs and
both box endpoints. M is also emitted for the textbook's factored form.
The arrays store the computed entries rather than recomputing M on reads. -/
namespace Penalty233
open EncodingSize Polynomial Finset
variable {m n : ℕ}

abbrev Grid (m n : ℕ) := Vector (Vector ℤ n) m
def pack (A : Matrix (Fin m) (Fin n) ℤ) : Grid m n :=
  Vector.ofFn fun i => Vector.ofFn (A i)
def view (a : Grid m n) : Matrix (Fin m) (Fin n) ℤ := fun i j => (a.get i).get j

@[simp] lemma unpack (A : Matrix (Fin m) (Fin n) ℤ) : view (pack A) = A := by
  ext; simp [view,pack]

structure Data (m n : ℕ) where
  rows : Grid m n
  rhs : Vector ℤ m
  lo : Vector ℤ n
  hi : Vector ℤ n
  Q : Grid n n
  linear : Vector ℤ n
  M : ℤ
  deriving Repr

def written (z : Data m n) :=
  m.size+n.size+2 + matBits (view z.rows) + integerVector z.rhs.get +
  integerVector z.lo.get + integerVector z.hi.get +
  matBits (view z.Q) + integerVector z.linear.get + integer z.M

def shift (a M : ℤ) := plus (read a) (read (-M))

lemma shift_paid (a M : ℤ) : Paid (shift a M) (integer a+integer M+1) := by
  have e : integer (-M) = integer M := by simp
  exact e ▸ (read_paid a).plus (read_paid (-M))

def adjusted (c : Fin n → ℤ) (M : ℤ) := Vector.ofFn fun j => shift (c j) M

def fields (m n : ℕ) := m*n+m+n+n+n*n+n+1

/-- Padded counter scans for gathering input fields, traversing rows,
reading diagonal indices, writing grid locations and copying entries.
The final output stream and the arithmetic are charged separately. -/
def move (m n l : ℕ) := (fields m n + 1) * ((l+1)*(8*l+16))

def build (A : Matrix (Fin m) (Fin n) ℤ) (b : Fin m → ℤ) (c : Fin n → ℤ) :
    Data m n × ℕ :=
  let w := compute A c
  let v := adjusted c w.val
  let z : Data m n := ⟨pack A,Vector.ofFn b,Vector.replicate n 0,Vector.replicate n 1,
    pack (fun i j => if i = j then w.val else 0),v.map Word.val,w.val⟩
  (z,w.ticks + (∑ j, (v.get j).ticks) + move m n (bits A b c) + written z)

variable (A : Matrix (Fin m) (Fin n) ℤ) (b : Fin m → ℤ) (c : Fin n → ℤ)

theorem breakdown :
    (build A b c).2 = (compute A c).ticks +
      (∑ j, (shift (c j) (compute A c).val).ticks) + move m n (bits A b c) +
      written (build A b c).1 := by
  simp only [build,adjusted,Vector.get_ofFn]

lemma rhs_eq : (build A b c).1.rhs.get = b := by funext i; simp [build]
lemma lo_eq (j) : (build A b c).1.lo.get j = 0 := by simp [build]
lemma hi_eq (j) : (build A b c).1.hi.get j = 1 := by simp [build]
lemma rows_eq : view (build A b c).1.rows = A := unpack _
lemma linear_eq (j) : (build A b c).1.linear.get j = c j - (compute A c).val := by
  simp [build,adjusted,shift,plus,read,sub_eq_add_neg]
lemma quad_eq (i j) : view (build A b c).1.Q i j = if i = j then (compute A c).val else 0 := by
  simp [build]
lemma penalty_eq : (build A b c).1.M = PenalizedQuadraticRelaxation.coefficient A c :=
  computes A c

lemma coord (j) : integer (c j) ≤ bits A b c := by
  have k : integer (c j) ≤ integerVector c :=
    single_le_sum (f := fun i => integer (c i)) (fun _ _ => Nat.zero_le _) (mem_univ j)
  exact k.trans (Nat.le_add_left _ _)

lemma dimensions : m ≤ bits A b c ∧ n ≤ bits A b c ∧ m*n ≤ bits A b c := by
  have := table A
  have := dim b
  have := dim c
  unfold bits; omega

def register (l : ℕ) := l+budget l+1

lemma adjusted_paid (j) :
    Paid (shift (c j) (compute A c).val) (register (bits A b c)) :=
  (shift_paid ..).mono (Nat.add_le_add (Nat.add_le_add (coord A b c j)
    (compute_paid A b c).fits) le_rfl)

def volume (l : ℕ) := l + l*1 + l*2 + l*(l*budget l) + l*register l + budget l

theorem output_size : written (build A b c).1 ≤ volume (bits A b c) := by
  let l := bits A b c
  let z := (build A b c).1
  have hn : n ≤ l := (dimensions A b c).2.1
  have hm : integer (compute A c).val ≤ budget l := (compute_paid A b c).fits
  have aux (v : Fin n → ℤ) (w : ℕ) (h : ∀ j, integer (v j) ≤ w) : integerVector v ≤ l*w := by
    have le : integerVector v ≤ ∑ _ : Fin n, w := sum_le_sum fun j _ => h j
    simpa using le.trans (show (∑ _ : Fin n, w) ≤ l*w by simpa using Nat.mul_le_mul_right w hn)
  have q : matBits (view z.Q) ≤ l*(l*budget l) := by
    have le : matBits (view z.Q) ≤ ∑ _ : Fin n, l*budget l := by
      apply sum_le_sum
      intro i _
      apply aux
      intro j
      unfold z; rw [quad_eq]
      split
      · exact hm
      · rw [show integer 0 = 1 by decide]
        unfold budget; omega
    simpa using le.trans (show (∑ _ : Fin n, l*budget l) ≤ l*(l*budget l)
      by simpa using Nat.mul_le_mul_right (l*budget l) hn)
  have h1 : integerVector z.lo.get ≤ l*1 := aux _ _ fun j => by
    unfold z; rw [lo_eq]; decide
  have h2 : integerVector z.hi.get ≤ l*2 := aux _ _ fun j => by
    unfold z; rw [hi_eq]; decide
  have h3 : integerVector z.linear.get ≤ l*register l := aux _ _ fun j => by
    unfold z; rw [linear_eq]; exact (adjusted_paid A b c j).fits
  unfold written volume
  rw [rows_eq,rhs_eq]
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
    (Nat.le_add_right _ _) h1) h2) q) h3) hm

end Penalty233
