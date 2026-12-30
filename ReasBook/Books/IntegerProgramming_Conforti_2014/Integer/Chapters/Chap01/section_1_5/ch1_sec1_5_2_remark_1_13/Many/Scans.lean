/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap01.section_1_5.ch1_sec1_5_2_remark_1_13.Many.Scale

/-! Binary register model. One scan of a register of length b reads
or writes b bits. The long-division loop brings down one bit, compares,
subtracts and writes the quotient bit. The multiplier scans one digit
per round and conditionally adds a shifted word. Include the high word,
a carry and signed correction; indexing, comparisons and copies use
linear scans. We count the table actually visited at each step. -/
namespace ColumnProgram
open EncodingSize GeneralHermite Finset
variable {m n : ℕ}

lemma scans_paid (A : Tab m n) (l : List (Op n)) : scans A l + code l ≤ replay A l := by
  induction l generalizing A with
  | nil => simp [scans,code,replay]
  | cons o l ih =>
    have h : code (o::l) = record o + code l := by simp [code]
    rw [scans,h,replay,add_add_add_comm]
    exact Nat.add_le_add (rec_le ..) (ih _)

lemma before {A : Tab m n} {z : Trace m n} (r : Runs A n z) (a : List (Op n))
    (o : Op n) (b : List (Op n)) (e : z.ops = a++o::b) :
    width (play A a) + o.bits ≤ z.cost := by
  have h := r.paid
  rw [e,replay_append,replay] at h
  have := work_le m n (width (play A a)+o.bits)
  omega

/-- Every partial denominator product fits the same input register as
the full product. This also covers arbitrary iteration order. -/
lemma partial_le (A : Mat m n) (i : Fin m) (s : Finset (Fin n)) :
    (∏ j ∈ s, (A i j).den).size ≤ size A := by
  have h : ∑ j ∈ s, rational (A i j) ≤ rationalMatrix A :=
    (sum_le_univ_sum_of_nonneg (fun j => Nat.zero_le _)).trans (ChapterOneCheck.row A i)
  have := partial_bits (A i) s
  unfold size
  omega

def prep (m n s : ℕ) := (n+3)*charge m n s
def prepScans (m n s : ℕ) := (n+3)*work m n s

lemma prep_paid (m n s : ℕ) : prepScans m n s ≤ prep m n s :=
  Nat.mul_le_mul_left _ ((Nat.le_add_right _ _).trans (work_le ..))

/-- m positive denominator fields and mn signed numerators, each with
a self-delimiting length and a sign bit. -/
def matrixBits (A : Mat m n) (Z : Tab m n) :=
  ∑ i, (2*(den (A i)).size+2 + ∑ j, (2*(Z i j).natAbs.size+2))

lemma output_paid (A : Mat m n) (Z : Tab m n) :
    matrixBits A Z ≤ charge m n (width Z + size A) := by
  let w := m+n+(width Z+size A)+5
  have u (i j) : (Z i j).natAbs.size ≤ width Z := by
    unfold width
    apply Finset.le_sup_of_le (mem_univ i)
    exact Finset.le_sup (f := fun j => (Z i j).natAbs.size) (mem_univ j)
  have e : matrixBits A Z ≤ ∑ _i : Fin m, (4*w + ∑ _j : Fin n, 4*w) := by
    refine Finset.sum_le_sum fun i _ => Nat.add_le_add ?_ (Finset.sum_le_sum fun j _ => ?_)
    · have := den_bits A i
      unfold w size; omega
    · have := u i j
      unfold w; omega
  simp only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at e
  apply e.trans
  have hw : 4*w ≤ 80*w^2 := by unfold w; nlinarith
  rw [show m * (4*w+n*(4*w)) = m*(n+1)*(4*w) by ring]
  exact Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.le_succ m)) hw

end ColumnProgram
