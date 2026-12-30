/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_DescentLast

namespace FlatnessBits.DescentDecision
open DescentJobs DescentSplice BranchSearch LayerSlices Binary Polynomial
open LayerBatch (record mass expected)
variable {m n : ℕ}
open DescentShared (raw)
open ProjectionPolynomial (size)
open FrontierFinish (region)

theorem indicator (rs : BranchTape.Queue 1) (hr : LayerImages.ready rs) :
    ∃ ok : Bool, PortBatch.test.Emits (PortProject.packets rs) [ok] ∧
      (ok = true ↔ (region rs).Nonempty) := by
  refine ⟨_,PortBatch.tested _,?_⟩
  cases rs with
  | nil => simp [PortProject.packets, PortBatch.pack, region]
  | cons r rs =>
    obtain ⟨_,hf⟩ := FrontierFinish.certified 1
    obtain ⟨z,_,_,hz,_⟩ := hf (r::rs) (fun x hx => (hr x hx).1)
    cases z with
    | none => exact False.elim ((Nat.not_lt_of_le (hr r List.mem_cons_self).2)
        (hz r List.mem_cons_self))
    | some x =>
      refine ⟨fun _ => ⟨x,hz⟩,fun _ => ?_⟩
      simp only [PortProject.packets,List.map_cons,PortProject.pair,PortBatch.pack]
      cases r.s.encode <;> rfl

def decideTape := DescentCost.bottom.seq PortBatch.test

/-- Feasibility on the shared tape of any eligible cut in dimension one.
The tape contains only geometric data, no feasibility flags or witnesses. -/
theorem decision : ∃ p : Polynomial ℕ, ∀ {m : ℕ}
    (A : Matrix (Fin m) (Fin 1) ℚ) (b : Fin m → ℚ),
    IsCompact (rational_matrix_polyhedron A b) → ∀ d, DescentControl.Eligible A b d →
    let x := raw A b d
    ∃ ok t, run decideTape.code x (decideTape.fuel x.length) = some ([ok],t) ∧
      (ok = true ↔ contains_integral_point (rational_matrix_polyhedron A b)) ∧
      t ≤ p.eval (size A b d) := by
  obtain ⟨p,hp⟩ := DescentLast.charged 0 decideTape
  refine ⟨p,?_⟩
  intro m A b hc d hd x
  have hn : d ≠ 0 := by
    rcases hd with ⟨i,hi,rfl⟩ | ⟨z,rfl⟩
    · exact (scan_spec A b hi).1
    · exact z.2.1
  obtain ⟨rs,w,he,hr,_,hu,_⟩ := LayerSlices.partition A b hc d hn
  obtain ⟨ok,ht,ho⟩ := indicator rs hr
  have hb := LayerBill.complete A b d hc hn he
  have hh := BitRoutine.chain (DescentShared.ready A b hc d hd).1
    (DescentProjection.projected DescentExit.leaf_ok A b d hb)
  have hemit : decideTape.Emits (raw A b d) [ok] :=
    BitRoutine.chain (show DescentCost.bottom.Emits _ _ from hh) ht
  obtain ⟨t,h,_,hl⟩ := hp A b hc d hd _ hemit
  rw [hu] at ho
  unfold x
  refine ⟨ok,t,h,?_,hl⟩
  rw [contains_integral_point_iff]
  exact ho

end FlatnessBits.DescentDecision
