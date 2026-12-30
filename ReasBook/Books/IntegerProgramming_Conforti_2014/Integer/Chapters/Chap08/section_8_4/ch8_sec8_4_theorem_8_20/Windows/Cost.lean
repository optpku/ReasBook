/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap08.section_8_4.ch8_sec8_4_theorem_8_20.Windows.Generate

namespace CuttingStockProblem.Cells820.Windows
open Polynomial

/-! Polynomial cost of all requests and replies and of the actual
feasibility-kernel runs. These are separate from local preparation. -/

noncomputable def requestPoly (m : ℕ) : Polynomial ℕ :=
  let q := C 2 * (C m + X + C 1) + C 5
  C (2*(height m).size+1) + C (2*(m+1).size+1) +
    C (height m) * (C (m+1) * q) + C (height m) * q

noncomputable def labelsPoly (m : ℕ) : Polynomial ℕ :=
  ((X+C 1) * C (2*(m+2)) * ((X+C 1)*(X+C 1)))^(m+1)

noncomputable def kernelPoly (m : ℕ) (e : Kernel) : Polynomial ℕ :=
  (e.terms.map (fun t => C t.2 * (requestPoly m)^t.1)).sum

lemma eval_request (m L : ℕ) : (requestPoly m).eval L = wireBound m L := by
  simp only [requestPoly,wireBound,eval_add,eval_C,eval_mul,eval_X]

lemma eval_labels (m L : ℕ) : (labelsPoly m).eval L = limit m L := by
  simp only [labelsPoly,limit,eval_add,eval_C,eval_mul,eval_X,eval_pow]

lemma eval_kernel (m L : ℕ) (e : Kernel) :
    (kernelPoly m e).eval L = e.fuel (wireBound m L) := by
  unfold kernelPoly Kernel.fuel
  induction e.terms with
  | nil => simp
  | cons u us ih =>
    simp only [List.map_cons,List.sum_cons,eval_add,eval_mul,eval_C,eval_pow,eval_request,ih]

noncomputable def billPoly (m : ℕ) (e : Kernel) : Polynomial ℕ :=
  labelsPoly m * (requestPoly m + C 2 * kernelPoly m e)

variable {m : ℕ} (p : CuttingStockProblem m) (e : Kernel)

theorem measured_le (b : Bill) (hb : Measured p e b ((active p).length^(m+1))) :
    b.calls ≤ limit m p.fieldBits ∧
    b.sent ≤ b.calls * wireBound m p.fieldBits ∧
    b.received + b.calls ≤ b.instructions ∧
    b.sent + b.received + b.instructions ≤ (billPoly m e).eval p.fieldBits := by
  obtain ⟨hc,hs,hr,hk⟩ := hb
  have hn : (active p).length^(m+1) ≤ limit m p.fieldBits := by
    rw [← windows_length]
    exact windows_bound p
  rw [hc,billPoly,eval_mul,eval_add,eval_request,eval_mul,eval_C,eval_kernel,eval_labels]
  refine ⟨hn,hs,hr,?_⟩
  refine le_trans ?_ (Nat.mul_le_mul_right _ hn)
  rw [Nat.mul_add,← Nat.mul_assoc,Nat.mul_comm _ 2,Nat.mul_assoc]
  omega

/-- One previously certified bank, chosen before the instance, suffices
for representative generation and can still be used for the job phase. -/
theorem fixed_generation (m : ℕ) :
    ∃ (bank : Bank m) (P : Polynomial ℕ), Certified bank ∧
      ∀ p : CuttingStockProblem m, ∃ (L : p.Plan) (b : Bill),
        generate p (bank (slot m)) = some (L,b) ∧
        (∀ s : p.Roll, (∀ t : p.Roll, label p s = label p t → t = s) → s ∈ L) ∧
        L.length ≤ ((p.fieldBits+1)*(2*(m+2))*((p.fieldBits+1)*(p.fieldBits+1)))^(m+1) ∧
        (L.map (label p)).Nodup ∧
        (∀ s : p.Roll, ∃ t ∈ L, label p t = label p s) ∧
        b.calls = (active p).length^(m+1) ∧ b.calls ≤ limit m p.fieldBits ∧
        b.sent ≤ b.calls * wireBound m p.fieldBits ∧
        b.received + b.calls ≤ b.instructions ∧
        b.sent + b.received + b.instructions ≤ P.eval p.fieldBits := by
  obtain ⟨bank,hb⟩ := bank_exists m
  refine ⟨bank,billPoly m (bank (slot m)),hb,fun q => ?_⟩
  obtain ⟨L,b,h,hc,hl,hd,ha,hm⟩ := generate_spec q _ (hb (slot m))
  exact ⟨L,b,h,hc,hl,hd,ha,hm.1,measured_le q _ b hm⟩

end CuttingStockProblem.Cells820.Windows
