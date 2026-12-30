/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap08.section_8_4.ch8_sec8_4_theorem_8_20.Windows.Cost

namespace CuttingStockProblem.Cells820.Windows
open FlatnessBits Dense
variable {m : ℕ} (p : CuttingStockProblem m) (e : Kernel)

/-- The certificate includes the unconsumed width. The outer decision
bit is not part of this vector. -/
def point (s : p.Roll) (j : Fin (m+1)) : ℤ := vec p s (finSuccEquiv m j)
def pointSize (s : p.Roll) := (vector (point p s)).length

lemma point_back (s : p.Roll) (a : Window p) (ha : label p s = target p a) :
    back p a (point p s) = some s := by
  exact (back_iff p a _ _).mpr ⟨by simp [point],ha⟩

theorem point_bound (s : p.Roll) :
    pointSize p s ≤ (m+1)*(2*p.fieldBits+2) := by
  have h (j : Fin (m+1)) : (integer (point p s j)).length ≤ 2*p.fieldBits+2 := by
    have he := Nat.size_le.mpr ((coord_bound p s (finSuccEquiv m j)).trans_lt
      ((le_max_left _ _).trans_lt p.field_fits))
    simp only [integer,point,List.length_cons,natural_length,Int.natAbs_natCast]
    omega
  rw [pointSize,vector,flat_length]
  exact (Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i)).trans (by simp)

set_option maxHeartbeats 600000 in
/-- The bits counted by query are from the same interpreter run as
the returned pattern. The solver emits exactly one bit in the empty case. -/
theorem query_wire (he : e.certified (m+1)) (a : Window p) :
    ∃ u b, query p a e = some (u,b) ∧ b.calls = 1 ∧
      b.sent = (payload p a).length ∧
      b.received = 1 + (u.toList.map (pointSize p)).sum := by
  obtain ⟨s,hc,he,hf⟩ := he
  rcases hc (mat (finSuccEquiv m).symm (rows p a)) (rhs (m+1) (rows p a)) with
    ⟨z,hz⟩|⟨_,hh⟩
  · obtain ⟨k,hk,_⟩ := Solver.measured hz
    obtain ⟨t,ht,hl⟩ := read_solution p a z.val z.property
    have eq : z.val = point p t := by
      have h := ((back_iff p a z.val t).mp ht).1
      funext j
      simpa [point] using h (finSuccEquiv m j)
    have hread : LegacyPolytope.readVector (m+1) (vector z.val) = some (z.val,[]) :=
      by simpa using LegacyPolytope.readVector_vector z.val []
    refine ⟨some t,⟨1,(payload p a).length,(false::vector z.val).length,k⟩,
      ?_,rfl,rfl,?_⟩
    · simp [query,payload,he,hf,hk,parse,hread,ht]
    · simp [eq,pointSize,Nat.add_comm]
  · obtain ⟨k,hk,_⟩ := Solver.measured hh
    refine ⟨none,⟨1,(payload p a).length,1,k⟩,?_,rfl,rfl,rfl⟩
    simp [query,payload,he,hf,hk,parse]

theorem collect_wire (he : e.certified (m+1)) (as : List (Window p)) {L : p.Plan} {b : Bill}
    (h : collect p e as = some (L,b)) :
    b.sent = (as.map (fun a => (payload p a).length)).sum ∧
    b.received = b.calls + (L.map (pointSize p)).sum ∧
    b.received ≤ b.calls + L.length*((m+1)*(2*p.fieldBits+2)) := by
  induction as generalizing L b with
  | nil =>
    simp [collect] at h
    obtain ⟨rfl,rfl⟩ := h
    simp
  | cons a as ih =>
    obtain ⟨u,c,hc,hcalls,hs,hr⟩ := query_wire p e he a
    cases ht : collect p e as with
    | none => simp [collect,hc,ht] at h
    | some t =>
      obtain ⟨l,d⟩ := t
      obtain ⟨hs',hr',hb'⟩ := ih ht
      simp [collect,hc,ht] at h
      obtain ⟨rfl,rfl⟩ := h
      refine ⟨by simp [Bill.plus,hs,hs'],?_,?_⟩
      · simp only [Bill.plus,hcalls,hr,hr',List.map_append,List.sum_append]
        omega
      · cases u with
        | none =>
          simp only [Bill.plus,hcalls,hr,Option.toList_none,List.nil_append,
            List.map_nil,List.sum_nil]
          omega
        | some s =>
          have := point_bound p s
          simp only [Bill.plus,hcalls,hr,Option.toList_some,List.cons_append,
            List.nil_append,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
            List.length_cons,Nat.succ_mul l.length]
          omega

theorem wire_exact (he : e.certified (m+1)) {L : p.Plan} {b : Bill}
    (h : generate p e = some (L,b)) :
    b.sent = ((windows p).map (fun a => (payload p a).length)).sum ∧
    b.received = b.calls + (L.map (pointSize p)).sum ∧
    b.received ≤ b.calls + L.length*((m+1)*(2*p.fieldBits+2)) :=
  collect_wire p e he _ h

end CuttingStockProblem.Cells820.Windows
