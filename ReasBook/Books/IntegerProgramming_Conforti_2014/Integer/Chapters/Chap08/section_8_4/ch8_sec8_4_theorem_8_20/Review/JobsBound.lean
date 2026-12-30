/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap08.section_8_4.ch8_sec8_4_theorem_8_20.Charges
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap08.section_8_4.ch8_sec8_4_theorem_8_20.Target

/-! Counts for the specific ordered-list enumeration of Cells820. These
results make no claim about the existence of a different fast solver. -/
namespace CuttingStockProblem.Cells820.Review

theorem jobs_length {m : ℕ} (p : CuttingStockProblem m) :
    (jobs p).length = testCount (anchors p).card ((m+2)*2^m) * (2^m+1) := by
  simp [jobs,List.length_flatMap,List.map_const',List.sum_replicate,plans_length]

theorem jobs_lower {m : ℕ} (p : CuttingStockProblem m) :
    (anchors p).card ^ ((m+2)*2^m) * (2^m+1) ≤ (jobs p).length := by
  have h (r k : ℕ) : r^k ≤ testCount r k := by
    induction k with
    | zero => simp [testCount]
    | succ k ih =>
      rw [testCount,pow_succ]
      exact (Nat.mul_le_mul_right _ ih).trans (Nat.le_succ _)
  rw [jobs_length]
  exact Nat.mul_le_mul_right _ (h _ _)

/-- The first match used in the actual list exists for each realized label. -/
theorem represented {m : ℕ} (p : CuttingStockProblem m) (s : p.Roll) :
    ∃ t ∈ anchors p, label p t = label p s := by
  cases e : p.rolls.find? (fun t => decide (label p t = label p s)) with
  | none =>
    have h := List.find?_eq_none.mp e s (p.mem_rolls s)
    simp at h
  | some t =>
    have raw := List.find?_some e
    have ht : label p t = label p s := of_decide_eq_true raw
    refine ⟨t,?_,ht⟩
    simp only [anchors,Finset.mem_filter,List.mem_toFinset,p.mem_rolls,true_and]
    rw [ht,e]

/-- Only the stock width varies. The demand is a single item. -/
def wide (n : ℕ) : CuttingStockProblem 1 :=
  ⟨fun _ => 1,3*2^n,fun _ => 1,fun _ => Nat.one_pos,fun _ => by
    change 0 < 3*2^n; positivity⟩

private def sample (n : ℕ) (j : Fin (n+1)) : (wide n).Roll :=
  ⟨fun _ => 3*2^j.val - 3, by
    rw [mem_cutting_patterns_iff]
    simp only [wide,Fin.sum_univ_one,one_mul]
    exact (Nat.sub_le _ _).trans (Nat.mul_le_mul_left 3
      (Nat.pow_le_pow_right (by decide) (Nat.le_of_lt_succ j.isLt)))⟩

lemma anchors_lower (n : ℕ) : n+1 ≤ (anchors (wide n)).card := by
  have key_index (j : Fin (n+1)) :
      (label (wide n) (sample n j) (some 0)).1.1 = j.val := by
    change ((3*2^j.val-3+3)/3).log2 = j.val
    have h : 3 ≤ 3*2^j.val := Nat.le_mul_of_pos_right _ (by positivity)
    rw [Nat.sub_add_cancel h,Nat.mul_div_cancel_left _ (by decide)]
    exact (Nat.log2_eq_iff (by positivity)).mpr
      ⟨le_rfl,Nat.pow_lt_pow_right Nat.one_lt_two (by omega)⟩
  choose t ht he using fun j => represented (wide n) (sample n j)
  let f : Fin (n+1) → ↥(anchors (wide n)) := fun j => ⟨t j,ht j⟩
  have inj : Function.Injective f := by
    intro i j e
    have eq : t i = t j := congrArg Subtype.val e
    apply Fin.ext
    rw [← key_index i,← key_index j,← he i,← he j,eq]
  simpa using Fintype.card_le_of_injective f inj

theorem wide_length (n : ℕ) : 3 * (n+1)^6 ≤ (jobs (wide n)).length := by
  rw [Nat.mul_comm]
  exact (Nat.mul_le_mul_right 3 (Nat.pow_le_pow_left (anchors_lower n) 6)).trans
    (jobs_lower (wide n))

lemma log_bound (n : ℕ) : cutting_stock_log_factor (wide n).largestEntry ≤ n+3 := by
  have h : (wide n).largestEntry = 3 * 2^n := by
    have hp : 1 ≤ 3 * 2^n := Nat.succ_le_of_lt (by positivity)
    simp [largestEntry,wide,Finset.univ_unique,max_eq_left hp]
  unfold cutting_stock_log_factor
  rw [h]
  apply Nat.succ_le_succ
  apply log_le
  rw [pow_add]
  have : 0 < 2^n := by positivity
  omega

theorem beyond (C c n : ℕ) (hn : C * 2^c ≤ n) :
    Fast820.limit (wide n) C c < (jobs (wide n)).length := by
  unfold Fast820.limit
  rw [Nat.mul_one]
  refine lt_of_le_of_lt (Nat.mul_le_mul (log_bound n) hn) (lt_of_lt_of_le ?_ (wide_length n))
  have h : (n+1)^2 ≤ (n+1)^6 := Nat.pow_le_pow_right (by omega) (by decide)
  nlinarith

theorem jobs_not_uniform : ¬ BitRun.UniformProduct (fun _ p => (jobs p).length) := by
  rintro ⟨C,c,h⟩
  exact (beyond C c _ le_rfl).not_ge (h 1 _)

end CuttingStockProblem.Cells820.Review
