/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap08.section_8_4.ch8_sec8_4_theorem_8_20.Bridge820.Rows

namespace CuttingStockProblem.Cells820.Bridge820
open BitRun Packing FlatnessBits

/-- The window reader already emitted canonical magnitudes. Keep the
rows as shared data rather than padding and normalizing them again. -/
def direct (problem : Word) (q : RawJob) (b : Word) : Work Source := do
  let w ← parseWord problem
  let v ← parseVec w.2
  let d ← parseVec v.2
  let ks ← unroll q.2.bits
  let ws ← visit trim v.1
  let ds ← visit trim d.1
  let sw ← trim w.1
  return ⟨ws,sw,ds,q.1,ks,b⟩

def transmit (problem : Word) (q : RawJob) (B : ℕ) : Work Bits := do
  send (← direct problem q B.bits)

variable {m : ℕ} (p : CuttingStockProblem m) (q : Job p) (B : ℕ)

lemma direct_eq :
    (direct (BitRun.input p) (job p q) B.bits).out = source p q B := by
  have h := congrArg Source.patterns (prepare_eq p q B)
  simp only [prepare,bind_out,pure_out] at h
  rw [← prepare_eq p q B]
  simp only [direct,job,prepare,bind_out,pure_out,h]
  rfl

lemma saved :
    (prepare (BitRun.input p) (vectors p q) q.2.bits B.bits).steps =
    (direct (BitRun.input p) (job p q) B.bits).steps +
      (visit (visit trim) (vectors p q)).steps + 1 := by
  simp only [direct,job,prepare,bind_steps,pure_steps]
  omega

theorem transmit_eq :
    (transmit (BitRun.input p) (job p q) B).out = payload p q B := by
  rw [transmit,bind_out,direct_eq,send_eq]

theorem transmit_saved :
    (feed (BitRun.input p) (vectors p q) q.2.bits B.bits).steps =
    (transmit (BitRun.input p) (job p q) B).steps +
      (visit (visit trim) (vectors p q)).steps + 1 := by
  rw [feed,transmit,bind_steps,bind_steps,prepare_eq,direct_eq,saved]
  omega

theorem packet (L : p.Plan) (r : RawJob)
    (hr : r ∈ (Assembly.build (List.ofFn p.demand) (L.map (BoxDecode.row p))).out)
    (hb : B ≤ goal p) :
    ∃ a ∈ Transfer.jobs p L, job p a = r ∧
      (transmit (BitRun.input p) r B).out = payload p a B ∧
      (transmit (BitRun.input p) r B).steps ≤ Fast820.limit p 2048000 7 ∧
      (transmit (BitRun.input p) r B).out.length ≤ bitsBound m p.fieldBits := by
  rw [build_rows] at hr
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hr
  obtain ⟨hd,he⟩ := Transfer.fits p L ha
  obtain ⟨h1,h2,h3⟩ := feed_uniform p a B hd he hb
  rw [transmit_saved] at h2
  rw [h1] at h3
  exact ⟨a,ha,rfl,transmit_eq p a B,by omega,by rw [transmit_eq]; exact h3⟩

end CuttingStockProblem.Cells820.Bridge820
