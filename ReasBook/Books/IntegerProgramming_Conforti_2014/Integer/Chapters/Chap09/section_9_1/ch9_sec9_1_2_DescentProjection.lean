/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_DescentJobs

namespace FlatnessBits.DescentProjection
open Binary BranchTape BranchSearch LiftPath LayerLedger LayerSlices DescentSplice DescentExit
open DescentJobs PortProject
variable {n m : ℕ} {f : BitRoutine}

def answerAt (c : Cut n) (e : Entry n) := push c.D (c.origin e.level) e.answer

theorem packets_cons (r : Residual n) (rs : Queue n) :
    packets (r::rs) = packet (some r) ++ packets rs := by
  simp only [packet, packets, Option.toList_some, List.map_cons, List.map_nil, pair,
    PortBatch.pack,List.append_nil,List.append_assoc]

theorem combined (c : Cut n) (es : List (Entry n)) :
    es.flatMap (fun e => packet (answerAt c e)) = packets (returned c es) := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    rw [List.flatMap_cons,ih,returned,returned,List.filterMap_cons]
    unfold answerAt
    cases h : push c.D (c.origin e.level) e.answer with
    | none => rfl
    | some r => exact (packets_cons r _).symm

theorem batch (hf : Implements n f) (c : Cut n)
    (A : Matrix (Fin m) (Fin (n+1)) ℚ) (b : Fin m → ℚ) (es : List (Entry n))
    (ha : ∀ e ∈ es, actual c A b e) :
    (runner f).Emits ((es.map Entry.level).flatMap (frame ∘ job c A b))
      (packets (returned c es)) := by
  rw [← combined,List.flatMap_map]
  have each (e : Entry n) (h : e ∈ es) :
      (one f).Emits (job c A b e.level) (packet (answerAt c e)) :=
    computed hf c A b e.level (a := e.answer) (t := e.steps) (ha e h).1
  have he := DescentJobs.traverse (α := Entry n) (f := one f)
    (job c A b ∘ Entry.level) (packet ∘ answerAt c) es each
  simpa only [runner,Function.comp_def] using he

theorem projected (hf : Implements n f)
    (A : Matrix (Fin m) (Fin (n+1)) ℚ) (b : Fin m → ℚ) (d : Fin (n+1) → ℤ)
    {vs : Queue (n+1)} {t : ℕ} (hb : LayerBill.bill A b d vs t) :
    (runner f).Emits (jobs A b d) (packets vs) := by
  obtain ⟨x,v,_,_,h⟩ := hb
  unfold jobs
  cases hi : Projection.extrema A b d with
  | none =>
    rw [hi] at h
    rw [h.1]
    exact DescentJobs.traverse (f := one f) (fun _ : Unit => []) (fun _ => []) [] (fun _ h => by cases h)
  | some p =>
    obtain ⟨l,u⟩ := p
    rw [hi] at h
    change LayerBill.records A b d l u vs v at h
    obtain ⟨a,g,w,es,_,_,_,he,ha,rfl,_⟩ := h
    have e := batch hf (makeCut d l u) A b es ha
    rw [he] at e
    exact e

end FlatnessBits.DescentProjection
