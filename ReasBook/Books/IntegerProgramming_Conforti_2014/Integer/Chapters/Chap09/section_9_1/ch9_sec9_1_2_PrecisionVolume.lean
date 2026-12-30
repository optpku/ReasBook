/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_PrecisionOutput

namespace FlatnessBits.Precision
open Moment FlatnessSupport
open scoped Matrix
variable {m n : ℕ} {H : ℝ}
open Polynomial Columns AxisCost MomentBatch Binary
variable (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)

theorem serialized (xs : List (Candidate m n)) (B : ℕ)
    (h : ∀ c ∈ xs, (input A b [c]).length ≤ B) :
    (input A b xs).length ≤ (frame (system A b)).length + xs.length * B := by
  induction xs with
  | nil => simp [input,RowProduct.items]
  | cons c xs ih =>
    have hc := h c (by simp)
    have ht := ih (fun v hv => h v (by simp [hv]))
    simp only [input,RowProduct.items,List.flatMap_cons,List.flatMap_nil,List.append_nil,
      List.length_append,List.length_cons,Nat.add_mul,one_mul] at hc ht ⊢
    omega

theorem count_at (k p L : ℕ) (hk : k ≤ 2 ^ p) (hm : m ≤ L) (hn : n ≤ L) :
    (trials m n k).length ≤ 2 ^ ((p + 2 + p) * (L*L + (L*L + (L+L)))) := by
  have hb : 2*k+1 ≤ 2 ^ (p + 2) := by
    rw [pow_add]
    have h0 : 0 < (2:ℕ)^p := by positivity
    omega
  rw [cardinality,pow_mul]
  apply le_trans _ (Nat.pow_le_pow_right (by positivity)
    (show n*n + (n*n + (n+m)) ≤ L*L + (L*L + (L+L)) by gcongr))
  rw [pow_add _ (p + 2) p]
  exact Nat.pow_le_pow_left (Nat.mul_le_mul hb hk) _

theorem accumulated (k p q : ℕ) (hk : k.size ≤ p)
    (hl : ∀ i ≤ k, (words A b i).length ≤ 2 ^ q) :
    volume A b k ≤ 2 ^ (p + (q + 1)) := by
  have h0 : k + 1 ≤ 2 ^ p := Nat.size_le.mp hk
  have h1 : 1 ≤ (2:ℕ) ^ q := by exact Nat.one_le_iff_ne_zero.mpr (by positivity)
  unfold volume
  have hs : ∑ i ∈ Finset.range (k+1), (words A b i).length ≤ (k+1) * 2 ^ q := by
    calc
      _ ≤ ∑ _ ∈ Finset.range (k+1), 2 ^ q := Finset.sum_le_sum fun i hi =>
        hl i (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
      _ = _ := by simp
  rw [pow_add _ p,pow_succ]
  calc
    _ ≤ k + 1 + (k+1) * 2 ^ q := Nat.add_le_add le_rfl hs
    _ = (k+1) * (1 + 2 ^ q) := by ring
    _ ≤ _ := Nat.mul_le_mul h0 (by omega)

theorem words_bound (k u v : ℕ) (ht : (trials m n k).length ≤ 2 ^ u)
    (hh : (frame (system A b)).length ≤ v)
    (hp : ∀ c ∈ trials m n k, (input A b [c]).length ≤ v) :
    (words A b k).length ≤ 2 ^ (u + 1 + v) := by
  have hu : 0 < (2:ℕ) ^ u := by positivity
  apply (serialized A b _ _ hp).trans
  rw [pow_add _ (u + 1),pow_succ]
  calc
    _ ≤ v + (trials m n k).length * v := Nat.add_le_add hh le_rfl
    _ = (1 + (trials m n k).length) * v := by ring
    _ ≤ _ := Nat.mul_le_mul (by omega) Nat.lt_two_pow_self.le

end FlatnessBits.Precision
