/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap08.section_8_4.ch8_sec8_4_theorem_8_20.BoxDecode.Read

namespace CuttingStockProblem.Cells820.BoxDecode
open BitRun FlatnessBits Dense

/-- Instrumentation for a single preassembled request. Only the steps
of read are charged here. The original bill is carried unchanged. -/
def query (widths : Vec) (e : Kernel) (req : Word) :
    Option (Option Vec × Windows.Bill × ℕ) := do
  let (out,k) ← FlatnessBits.run e.code req (e.fuel req.length)
  let r := read widths out
  let ans ← r.out
  return (ans,⟨1,req.length,out.length,k⟩,r.steps)

def perCall (m L : ℕ) := 1 + (m+1)*(2*L+2) + (2*m+4)

variable {m : ℕ} (p : CuttingStockProblem m) (e : Kernel) (a : Windows.Window p)

set_option maxHeartbeats 600000 in
/-- The canonical wire format follows from the actual certificate for
this matrix, including the first (unused width) coordinate. -/
theorem certified_reply (he : e.certified (m+1)) :
    ∃ u k, FlatnessBits.run e.code (Windows.payload p a)
        (e.fuel (Windows.payload p a).length) = some (reply p u,k) ∧
      Windows.Answer p a u := by
  obtain ⟨s,hc,he,hf⟩ := he
  rcases hc (mat (finSuccEquiv m).symm (Windows.rows p a))
      (rhs (m+1) (Windows.rows p a)) with ⟨z,hz⟩|⟨hn,hh⟩
  · obtain ⟨k,hk,_⟩ := Solver.measured hz
    obtain ⟨t,ht,hl⟩ := Windows.read_solution p a z.val z.property
    have eq : z.val = Windows.point p t := by
      have h := ((Windows.back_iff p a z.val t).mp ht).1
      funext j
      simpa [Windows.point] using h (finSuccEquiv m j)
    refine ⟨some t,k,?_,hl⟩
    simp [Windows.payload,he,hf,hk,reply,eq]
  · obtain ⟨k,hk,_⟩ := Solver.measured hh
    refine ⟨none,k,?_,mt (Windows.feasible_iff p a).mpr hn⟩
    simp [Windows.payload,he,hf,hk,reply]

lemma reply_bound (u : Option p.Roll) :
    (reply p u).length + u.toList.length * (2*m+4) ≤ perCall m p.fieldBits := by
  cases u with
  | none => simp [reply,perCall]; omega
  | some s =>
    have h := Windows.point_bound p s
    unfold Windows.pointSize at h
    simp only [reply,List.length_cons,Option.toList_some,List.length_nil,
      perCall]
    omega

/-- A plug-in statement for any caller that already holds this run's
reply. No second run and no dynamic feasibility test are needed. -/
theorem read_run (he : e.certified (m+1)) (widths : Vec) (hw : widths.length = m)
    {out : Word} {k : ℕ}
    (hr : FlatnessBits.run e.code (Windows.payload p a)
      (e.fuel (Windows.payload p a).length) = some (out,k)) :
    ∃ u, Windows.parse p a out = some u ∧ Windows.Answer p a u ∧
      (read widths out).out = some (u.map (row p)) ∧
      (read widths out).steps = out.length + u.toList.length * (2*m+4) ∧
      (read widths out).steps ≤ perCall m p.fieldBits := by
  obtain ⟨u,k',hr',ha⟩ := certified_reply p e a he
  have hout := (Prod.mk.inj (Option.some.inj (hr.symm.trans hr'))).1
  rw [hout,read_reply p widths hw]
  exact ⟨u,parse_reply p a ha,ha,rfl,rfl,reply_bound p u⟩

/-- Same solver bill, same pattern and exact extra decoding cost. -/
theorem query_spec (he : e.certified (m+1)) (widths : Vec) (hw : widths.length = m) :
    ∃ u b, Windows.query p a e = some (u,b) ∧ Windows.Answer p a u ∧
      query widths e (Windows.payload p a) =
        some (u.map (row p),b,b.received + u.toList.length * (2*m+4)) ∧
      b.received + u.toList.length * (2*m+4) ≤ perCall m p.fieldBits := by
  obtain ⟨u,k,hr,ha⟩ := certified_reply p e a he
  refine ⟨u,⟨1,(Windows.payload p a).length,(reply p u).length,k⟩,
    ?_,ha,?_,reply_bound p u⟩
  · simp [Windows.query,hr,parse_reply p a ha]
  · simp [query,hr,read_reply p widths hw]

end CuttingStockProblem.Cells820.BoxDecode
