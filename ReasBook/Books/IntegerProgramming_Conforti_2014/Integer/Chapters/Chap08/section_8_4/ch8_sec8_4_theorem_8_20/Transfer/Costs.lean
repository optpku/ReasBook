/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap08.section_8_4.ch8_sec8_4_theorem_8_20.Transfer.Search

namespace CuttingStockProblem.Cells820.Transfer
open Polynomial
variable {m : ℕ} (p : CuttingStockProblem m) (bank : Bank m)

/-- Call bound for every list size r, including repetitions. -/
def callsBound (m w r : ℕ) :=
  (m+w+3) * ((r+1)^((m+2)*2^m) * (2^m+1))

theorem calls_mono (m w : ℕ) {r s : ℕ} (h : r ≤ s) :
    callsBound m w r ≤ callsBound m w s :=
  Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _
    (Nat.pow_le_pow_left (Nat.add_le_add_right h 1) _))

theorem calls_bound (L : p.Plan) :
    ((goal p).log2+2)*(jobs p L).length ≤ callsBound m p.fieldBits L.length := by
  have h := log_le (power p).2.2.le
  unfold digits at h
  exact Nat.mul_le_mul (by omega) (job_count p L)

/-- Both counters and the optimal table belong to one and the same execution. -/
theorem solve_bound (L : p.Plan) (cover : Covers p L) (ok : Certified bank) :
    ∃ t s, solve p bank L = some (t,s) ∧
      s.calls ≤ callsBound m p.fieldBits L.length ∧ s.calls ≤ s.instructions ∧
      s.instructions ≤ s.calls * (capPoly bank).eval p.fieldBits ∧
      ExactDemand p.demand (p.tableUsage t) ∧ (p.tableUsage t).IsOptimal p.demand := by
  obtain ⟨t,s,hs,hw,hopt⟩ := solve_spec p bank L cover ok
  exact ⟨t,s,hs,hw.1.trans (calls_bound p L),hw.2.1,hw.2.2,hopt⟩

/-- No length hypothesis. The dependence on list length is separated
from the polynomial in the field width. -/
theorem fixed_call_factored (m : ℕ) :
    ∃ (e : Bank m) (P : Polynomial ℕ), Certified e ∧ ∀ q : CuttingStockProblem m,
      ∀ L : q.Plan, Covers q L →
      ∃ t s, solve q e L = some (t,s) ∧
        s.calls ≤ callsBound m q.fieldBits L.length ∧ s.calls ≤ s.instructions ∧
        s.instructions ≤ P.eval q.fieldBits * (L.length+1)^((m+2)*2^m) ∧
        ExactDemand q.demand (q.tableUsage t) ∧ (q.tableUsage t).IsOptimal q.demand := by
  obtain ⟨e,he⟩ := bank_exists m
  refine ⟨e,(C m + X + C 3) * C (2^m+1) * capPoly e,he,fun q L h => ?_⟩
  obtain ⟨t,s,hs,hc,hlo,hhi,hopt⟩ := solve_bound q e L h he
  refine ⟨t,s,hs,hc,hlo,(hhi.trans (Nat.mul_le_mul_right _ hc)).trans_eq ?_,hopt⟩
  simp only [eval_mul,eval_add,eval_C,eval_X,callsBound]
  ring

/-- Any polynomial list-length bound gives a polynomial in the field width
for the actual ILP instruction total, at fixed m. -/
theorem fixed_call_polynomial_of_length (m : ℕ) (R : Polynomial ℕ) :
    ∃ (e : Bank m) (P : Polynomial ℕ), Certified e ∧ ∀ q : CuttingStockProblem m,
      ∀ L : q.Plan, Covers q L → L.length ≤ R.eval q.fieldBits →
      ∃ t s, solve q e L = some (t,s) ∧
        s.calls ≤ callsBound m q.fieldBits (R.eval q.fieldBits) ∧
        s.calls ≤ s.instructions ∧ s.instructions ≤ P.eval q.fieldBits ∧
        ExactDemand q.demand (q.tableUsage t) ∧ (q.tableUsage t).IsOptimal q.demand := by
  obtain ⟨e,P,he,h⟩ := fixed_call_factored m
  refine ⟨e,P * (R + C 1)^((m+2)*2^m),he,fun q L cover hlen => ?_⟩
  obtain ⟨t,s,hs,hc,hlo,hhi,hopt⟩ := h q L cover
  refine ⟨t,s,hs,hc.trans (calls_mono _ _ hlen),hlo,hhi.trans ?_,hopt⟩
  rw [eval_mul,eval_pow,eval_add,eval_C]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right hlen 1) _)

/-- Capacity of the finite tag space at field width w. -/
def tagBound (m w : ℕ) :=
  ((w+1) * (2*(m+2)) * ((w+1)*(w+1)))^(m+1)

/-- With one entry per nonempty tag, the original call count and polynomial
are applicable unchanged. Only the length and singleton coverage are used. -/
theorem fixed_call_polynomial (m : ℕ) :
    ∃ (e : Bank m) (P : Polynomial ℕ), Certified e ∧ ∀ q : CuttingStockProblem m,
      ∀ L : q.Plan, Covers q L → L.length ≤ tagBound m q.fieldBits →
      ∃ t s, solve q e L = some (t,s) ∧
        s.calls ≤ countBound m q.fieldBits ∧ s.calls ≤ s.instructions ∧
        s.instructions ≤ P.eval q.fieldBits ∧
        ExactDemand q.demand (q.tableUsage t) ∧ (q.tableUsage t).IsOptimal q.demand := by
  obtain ⟨e,he⟩ := bank_exists m
  refine ⟨e,countPoly m * capPoly e,he,fun q L cover hlen => ?_⟩
  obtain ⟨t,s,hs,hc,hlo,hhi,hopt⟩ := solve_bound q e L cover he
  have hub : s.calls ≤ countBound m q.fieldBits := hc.trans (calls_mono _ _ hlen)
  refine ⟨t,s,hs,hub,hlo,hhi.trans ?_,hopt⟩
  rw [eval_mul,poly_count]
  exact Nat.mul_le_mul_right _ hub

end CuttingStockProblem.Cells820.Transfer
