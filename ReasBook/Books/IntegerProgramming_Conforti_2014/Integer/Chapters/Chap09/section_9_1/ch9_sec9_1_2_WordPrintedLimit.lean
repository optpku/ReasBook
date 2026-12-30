/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_WordPrinted
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_WordSweepLimit
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_WordAdjacentLimit
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_PrintedLength

/-! The arithmetic executed across all rounds in fixed dimension.
Condition (i) controls each swept representative and exchanging two
columns preserves its encoded length. Host dispatch, permutation and
word preparation are outside this arithmetic subtotal. -/
namespace FlatnessBits.WordPrintedLimit
open Conforti96 RationalSweep RationalAdjacent PrintedRun RestoreSize WordPrinted Polynomial
variable {n : ℕ}

theorem swap_size (V : Change n) (i : Fin (n - 1)) :
    matrixSize (interchange V i) = matrixSize V := by
  unfold matrixSize
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [EncodingSize.integerVector_eq_sum,interchange,Matrix.mul_swap_apply_equiv]
  exact Equiv.sum_comp (Equiv.swap (left n i) (right n i))
    (fun k ↦ EncodingSize.integer (V j k))

theorem debit_bound (n : ℕ) : ∃ p : Polynomial ℕ, ∀ (B : RationalBasis n) (U : Change n),
    debit B U ≤ p.eval (B.encodingSize + matrixSize U) := by
  obtain ⟨p,hp⟩ := WordSweepLimit.certified n
  obtain ⟨q,hq⟩ := WordAdjacentLimit.certified n
  refine ⟨p + q.comp (X+p),?_⟩
  intro B U
  have h := hp B U
  simp only [debit,eval_add,eval_comp,eval_X]
  exact Nat.add_le_add ((Nat.le_add_right _ _).trans h)
    ((hq B _).trans (evalMono q (Nat.add_le_add (Nat.le_add_right _ _)
      ((Nat.le_add_left _ _).trans h))))

theorem total_bound (n : ℕ) : ∃ p : Polynomial ℕ, ∀ (B : RationalBasis n) (m : ℕ),
    total B m 1 ≤ m * p.eval B.encodingSize := by
  obtain ⟨p,hp⟩ := debit_bound n
  obtain ⟨q,hq⟩ := PrintedLength.polynomial
  let w := q + C (matrixSize (1 : Change n))
  refine ⟨p.comp (X+w),?_⟩
  intro B m
  rw [eval_comp,eval_add,eval_X]
  suffices h : ∀ U : Change n, IsUnit U.det → phi B U ≤ phi B 1 →
      matrixSize U ≤ w.eval B.encodingSize →
      total B m U ≤ m * p.eval (B.encodingSize + w.eval B.encodingSize) by
    exact h 1 (by simp) le_rfl (by simp [w])
  induction m with
  | zero => intro U _ _ _; simp [total]
  | succ m ih =>
    intro U hu hu' hs
    rw [total,Nat.succ_mul,add_comm (m * _)]
    refine Nat.add_le_add ((hp B U).trans (evalMono p (Nat.add_le_add_left hs _))) ?_
    cases h : pick B (sweep B U n) with
    | none => exact Nat.zero_le _
    | some i =>
      obtain ⟨hv,he,hc⟩ := complete B U hu
      have hv' : phi B (sweep B U n) ≤ phi B 1 := by
        rwa [← invariant B U _ hu hv he]
      obtain ⟨ht,hd⟩ := (PrintedRun.step B U hu i h).progress
      refine ih _ ht (by omega) ?_
      rw [swap_size]
      exact (hq B _ hv hv' hc).trans (by simp [w])

theorem certified (n : ℕ) : ∃ p : Polynomial ℕ, ∀ B : RationalBasis n,
    WordPrinted.cost B ≤ p.eval B.encodingSize := by
  obtain ⟨p,hp⟩ := total_bound n
  let rounds : Polynomial ℕ := 3 * (((C n + (C n + 4*X)) * C n) * C n + 1)
  refine ⟨rounds * p,?_⟩
  intro B
  rw [eval_mul,show rounds.eval B.encodingSize = PrintedRun.limit B by
    simp [rounds,PrintedRun.limit]]
  exact hp B _

end FlatnessBits.WordPrintedLimit
