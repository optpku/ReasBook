/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap08.section_8_4.ch8_sec8_4_theorem_8_20.Bridge820.Front

namespace CuttingStockProblem.Cells820.Bridge820
open BitRun Binary Polynomial

/-- Read a little-endian demand into the binary register representation
used by the search controller, consuming one bit per recursive step. -/
def register : Word → Work ℕ
  | [] => pure 0
  | b::bs => do return b.toNat + 2 * (← register bs)

lemma register_spec (bs : Word) :
    (register bs).out = value bs ∧ (register bs).steps = 2*bs.length+1 := by
  induction bs <;> simp_all [register,value]
  omega

def header (x : Word) : Work (Vec × List ℕ) := do
  let a ← parseWord x
  let w ← parseVec a.2
  let d ← parseVec w.2
  let ns ← visit register d.1
  return (w.1,ns)

noncomputable def headerPoly (m : ℕ) : Polynomial ℕ :=
  C (9+12*m) + C (2+6*m)*X

variable {m : ℕ} (p : CuttingStockProblem m)

theorem header_out : (header (input p)).out = (ws p,List.ofFn p.demand) := by
  simp only [header,input,bind_out,parseWord_spec,parseVec_spec,visit_spec,pure_out,
    ds,vector,List.map_ofFn,Function.comp_def,(register_spec _).1,value_word _ _ (fieldD p _)]

theorem header_cost : (header (input p)).steps = (headerPoly m).eval p.fieldBits := by
  simp only [header,input,bind_steps,parseWord_spec,parseVec_spec,visit_steps,pure_steps,
    ds,ws,stock,vector,List.length_ofFn,List.map_ofFn,Function.comp_def,(register_spec _).2,
    word_length,List.ofFn_const,List.sum_replicate,smul_eq_mul,headerPoly,eval_add,eval_mul,
    eval_C,eval_X]
  ring

end CuttingStockProblem.Cells820.Bridge820
