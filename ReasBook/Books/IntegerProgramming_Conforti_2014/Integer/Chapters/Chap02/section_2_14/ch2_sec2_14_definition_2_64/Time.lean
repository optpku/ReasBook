/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap02.section_2_14.ch2_sec2_14_definition_2_64.Convert

namespace Penalty233
open EncodingSize Polynomial Finset

noncomputable def outputPoly : Polynomial ℕ :=
  let b := 4*X+18
  X+X*1+X*2+X*(X*b)+X*(X+b+1)+b

noncomputable def timePoly : Polynomial ℕ :=
  let b := 4*X+18
  let w := X+b+1
  let copies := (X+X+X+X+X*X+X+1+1)*((X+1)*(8*X+16))
  b*(8*(b+2)^2)+X*(w*(8*(w+2)^2))+copies+outputPoly

lemma output_eval (l : ℕ) : outputPoly.eval l = volume l := by
  simp only [outputPoly,volume,budget,register,eval_add,eval_mul,eval_X,eval_one,eval_ofNat]

lemma time_eval (l : ℕ) : timePoly.eval l = budget l*cell (budget l)+
    l*(register l*cell (register l))+
    (l+l+l+l+l*l+l+1+1)*((l+1)*(8*l+16))+volume l := by
  simp only [timePoly,output_eval,cell,budget,register,eval_add,eval_mul,eval_X,eval_pow,
    eval_one,eval_ofNat]

variable {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (b : Fin m → ℤ) (c : Fin n → ℤ)

theorem cost : (build A b c).2 ≤ timePoly.eval (bits A b c) := by
  let l := bits A b c
  have hm : m ≤ l := (dimensions A b c).1
  have hn : n ≤ l := (dimensions A b c).2.1
  have hmn : m*n ≤ l := (dimensions A b c).2.2
  have sum : (∑ j, (shift (c j) (compute A c).val).ticks) ≤ l*(register l*cell (register l)) := by
    apply le_trans (b := ∑ _ : Fin n, register l*cell (register l))
    · exact sum_le_sum fun j _ => (adjusted_paid A b c j).time
    · simpa using Nat.mul_le_mul_right (register l*cell (register l)) hn
  rw [breakdown,time_eval]
  refine Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (compute_paid A b c).time sum) ?_)
    (output_size A b c)
  have he : fields m n ≤ l+l+l+l+l*l+l+1 := by
    have := Nat.mul_le_mul hn hn
    unfold fields
    omega
  exact Nat.mul_le_mul_right _ (Nat.add_le_add he le_rfl)

structure Input where
  m : ℕ
  n : ℕ
  A : Matrix (Fin m) (Fin n) ℤ
  b : Fin m → ℤ
  c : Fin n → ℤ

abbrev Output := Σ m n, Data m n

def convert (i : Input) : Output × ℕ :=
  let z := build i.A i.b i.c
  (⟨i.m,i.n,z.1⟩,z.2)

noncomputable def transform :
    PolynomialTimeMap Input Output (fun i => bits i.A i.b i.c) (fun z => written z.2.2) where
  toFun i := (convert i).1
  runtime i := (convert i).2
  timeBound := timePoly
  runtime_le i := cost i.A i.b i.c
  outputSizeBound := outputPoly
  outputSize_le i := by rw [output_eval]; exact output_size i.A i.b i.c

end Penalty233
