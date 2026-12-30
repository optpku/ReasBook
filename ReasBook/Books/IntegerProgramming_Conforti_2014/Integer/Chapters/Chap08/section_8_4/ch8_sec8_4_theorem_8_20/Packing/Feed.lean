/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap08.section_8_4.ch8_sec8_4_theorem_8_20.Packing.Uniform

namespace CuttingStockProblem.Cells820.Packing
open BitRun FlatnessBits

/-- Internal interface for a job already held as bit lists. It consumes
the original problem input directly, with no intermediate job packet. -/
def prepare (problem : Word) (patterns : List Vec) (h b : Word) : Work Source := do
  let w ← parseWord problem
  let v ← parseVec w.2
  let d ← parseVec v.2
  let ps ← visit (visit trim) patterns
  let ks ← unroll h
  let ws ← visit trim v.1
  let ds ← visit trim d.1
  let sw ← trim w.1
  return ⟨ws,sw,ds,ps,ks,b⟩

def feed (problem : Word) (patterns : List Vec) (h b : Word) : Work Bits := do
  send (← prepare problem patterns h b)

variable {m : ℕ} (p : CuttingStockProblem m) (q : Job p) (B : ℕ)

def vectors := q.1.map fun s => BitRun.vector p.fieldBits s.val

lemma prepare_eq :
    (prepare (BitRun.input p) (vectors p q) q.2.bits B.bits).out = source p q B := by
  rw [← read_eq p q B]
  simp only [prepare,readSource,packet,bind_out,pure_out,parseWord_spec,parseVec_spec,
    visit_spec,records,vectors,List.map_map,Function.comp_def,readPattern]

lemma prepare_le :
    (prepare (BitRun.input p) (vectors p q) q.2.bits B.bits).steps ≤
      (readSource (packet p q B)).steps := by
  have ht : (visit (visit trim) (vectors p q)).steps ≤ (visit readPattern (records p q)).steps := by
    rw [recordsRead,visit_steps]
    simp only [vectors,List.length_map,List.map_map,Function.comp_def,visits,
      List.map_const',List.sum_replicate,smul_eq_mul]
    gcongr; omega
  simp only [prepare,readSource,packet,bind_steps,pure_steps,parseWord_spec,parseVec_spec]
  omega

theorem feed_eq :
    (feed (BitRun.input p) (vectors p q) q.2.bits B.bits).out = payload p q B := by
  rw [feed,bind_out,prepare_eq,send_eq]

theorem feed_steps (hd : dim p q ≤ maxDim m) (he : q.2 ≤ 2^m) (hb : B ≤ goal p) :
    (feed (BitRun.input p) (vectors p q) q.2.bits B.bits).steps ≤ total m p.fieldBits := by
  refine le_trans ?_ (deliver_steps p q B hd he hb)
  rw [feed,deliver,bind_steps,bind_steps,prepare_eq,read_eq]
  exact Nat.add_le_add_right (Nat.add_le_add_right (prepare_le p q B) _) _

/-- Output and actual charge of the same execution, including the
four-instruction relay, for arbitrary numerically bounded jobs. -/
theorem feed_uniform (hd : dim p q ≤ maxDim m) (he : q.2 ≤ 2^m) (hb : B ≤ goal p) :
    let r := feed (BitRun.input p) (vectors p q) q.2.bits B.bits
    r.out = payload p q B ∧ r.steps ≤ Fast820.limit p 2048000 7 ∧
      r.out.length ≤ bitsBound m p.fieldBits := by
  exact ⟨feed_eq p q B,(feed_steps p q B hd he hb).trans (total_uniform p),
    by rw [feed_eq]; exact length_bound p ⟨hd,he⟩ hb⟩

end CuttingStockProblem.Cells820.Packing
