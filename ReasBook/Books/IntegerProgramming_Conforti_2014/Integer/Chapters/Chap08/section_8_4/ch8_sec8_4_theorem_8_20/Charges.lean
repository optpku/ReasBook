/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap08.section_8_4.ch8_sec8_4_theorem_8_20.Lengths

/-! Polynomial bound in the entry bit width for the sum of actual solver
instruction counts. The ambient dimension is fixed before the polynomial.
This does not account for the cost of generating the list of patterns. -/
namespace CuttingStockProblem.Cells820
open Polynomial
variable {m : ℕ} (p : CuttingStockProblem m) (bank : Bank m)

def countBound (m L : ℕ) :=
  (m+L+3) * (((((L+1) * (2*(m+2)) * ((L+1)*(L+1)))^(m+1) + 1)^((m+2)*2^m)) *
    (2^m+1))

theorem count_bound : ((goal p).log2+2)*(jobs p).length ≤ countBound m p.fieldBits := by
  have h := log_le (power p).2.2.le
  unfold digits at h
  exact Nat.mul_le_mul (by omega) (job_count p)

noncomputable def sizePoly (m : ℕ) : Polynomial ℕ :=
  C (2*(2*(side m).size+1)) +
    C (side m) * (C (side m) * (C 2 * (C m + X + C 1) + C 5)) +
    C (side m) * (C 2 * (C m + X + C 1) + C 5)

noncomputable def countPoly (m : ℕ) : Polynomial ℕ :=
  (C m + X + C 3) * ((((X + C 1) * C (2*(m+2)) * ((X + C 1)*(X + C 1)))^(m+1) +
    C 1)^((m+2)*2^m) * C (2^m+1))

lemma poly_size (m L : ℕ) : (sizePoly m).eval L = bitsBound m L := by
  simp only [sizePoly,bitsBound,eval_add,eval_C,eval_mul,eval_X]

lemma poly_count (m L : ℕ) : (countPoly m).eval L = countBound m L := by
  simp only [countPoly,countBound,eval_add,eval_C,eval_mul,eval_X,eval_pow]

noncomputable def charges (m : ℕ) (ts : List (ℕ × ℕ)) : Polynomial ℕ :=
  (ts.map (fun t => C t.2 * (sizePoly m)^t.1)).sum

theorem fuel_bound (ts : List (ℕ × ℕ)) {b L : ℕ} (h : b ≤ bitsBound m L) :
    (ts.map (fun t => t.2 * b^t.1)).sum ≤ (charges m ts).eval L := by
  induction ts with
  | nil => simp [charges]
  | cons t ts ih =>
    simp only [charges,List.map_cons,List.sum_cons,eval_add,eval_mul,eval_C,
      eval_pow,poly_size]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h _)) ih

noncomputable def capPoly : Polynomial ℕ := ∑ i, charges m (bank i).terms

theorem cap_bound : cap p bank ≤ (capPoly bank).eval p.fieldBits := by
  unfold cap
  apply Finset.sup_le
  intro q hq
  apply Finset.sup_le
  intro B hb
  have hj := List.mem_toFinset.mp hq
  have hB := Nat.le_of_lt_succ (Finset.mem_range.mp hb)
  refine (fuel_bound _ (payload_bound p hj hB)).trans ?_
  unfold capPoly
  rw [eval_finsetSum]
  exact Finset.single_le_sum (f := fun i => (charges m (bank i).terms).eval p.fieldBits)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ
      (⟨min (dim p q) (maxDim m),Nat.lt_succ_of_le (min_le_right _ _)⟩ : Fin (maxDim m+1)))

theorem fixed_call_polynomial (m : ℕ) :
    ∃ (e : Bank m) (P : Polynomial ℕ), Certified e ∧ ∀ q : CuttingStockProblem m,
      ∃ t s, solve q e = some (t,s) ∧
        s.calls ≤ countBound m q.fieldBits ∧ s.calls ≤ s.instructions ∧
        s.instructions ≤ P.eval q.fieldBits ∧
        ExactDemand q.demand (q.tableUsage t) ∧ (q.tableUsage t).IsOptimal q.demand := by
  obtain ⟨e,he⟩ := bank_exists m
  refine ⟨e,countPoly m * capPoly e,he,fun q => ?_⟩
  obtain ⟨t,s,hs,hw,hopt⟩ := solve_spec q e he
  have hc := hw.1.trans (count_bound q)
  refine ⟨t,s,hs,hc,hw.2.1,hw.2.2.trans ?_,hopt⟩
  rw [eval_mul,poly_count]
  exact Nat.mul_le_mul hc (cap_bound q e)

end CuttingStockProblem.Cells820
