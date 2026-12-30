/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap08.section_8_4.ch8_sec8_4_theorem_8_20.SearchDecode.Recover

namespace CuttingStockProblem.Cells820.SearchDecode
open FlatnessBits Dense
variable {m : ℕ} (p : CuttingStockProblem m) (q : Job p) (B : ℕ)

/-- A certified program returns either the infeasibility token or the
canonical signed vector of a nonnegative integral point. In both cases
the bit-list result represents precisely the old parse result. -/
theorem reply (e : Kernel) (cert : e.certified (dim p q)) (hf : Transfer.Fits p q)
    (hb : B ≤ goal p) :
    ∃ out k a, FlatnessBits.run e.code (payload p q B) (e.fuel (payload p q B).length) =
      some (out,k) ∧ parse p q B out = some a ∧ Answer p q B a ∧
      (decode (Packing.source p q B) out).out = some (a.map (render p)) ∧
      (decode (Packing.source p q B) out).steps ≤ unitCost m (digits p) := by
  obtain ⟨s,hc,he,hs⟩ := cert
  rcases hc (mat (number p q) (systemRows p q B)) (rhs (dim p q) (systemRows p q B)) with
    ⟨z,hz⟩|⟨hn,hn'⟩
  · obtain ⟨k,hk,_⟩ := Solver.measured hz
    have hv := read_solution p q B z.val z.property
    have hn := ((Dense.member (number p q) (systemRows p q B) z.val).mp z.property).1
    let x := fun i => (z.val (number p q i)).toNat
    let t := recover p q (left p q x) (right p q x) hv.1
    have ht : back p q B z.val = some t := by simp only [back,dif_pos hv,t,x]
    have hread : LegacyPolytope.readVector (dim p q) (vector z.val) = some (z.val,[]) :=
      by simpa using LegacyPolytope.readVector_vector z.val []
    refine ⟨false :: vector z.val,k,some t,?_,?_,recover_spec p q B _ _ hv,?_⟩
    · rw [he,hs]; exact hk
    · simp [parse,hread,ht]
    · rw [Writeback.body_eq p q z.val hn]
      exact decode_body p q hv hb hf
  · obtain ⟨k,hk,_⟩ := Solver.measured hn'
    refine ⟨[true],k,none,?_,rfl,hn,rfl,?_⟩
    · rw [he,hs]; exact hk
    · change 1 ≤ unitCost m (digits p)
      unfold unitCost; omega

/-- Every actual solver answer, including negative answers on probes
that search immediately continues past. -/
theorem reply_at {e : Kernel} (cert : e.certified (dim p q)) (hf : Transfer.Fits p q)
    (hb : B ≤ goal p) {out k}
    (hr : FlatnessBits.run e.code (payload p q B) (e.fuel (payload p q B).length) =
      some (out,k)) :
    (decode (Packing.source p q B) out).out = (parse p q B out).map (Option.map (render p)) ∧
    (decode (Packing.source p q B) out).steps ≤ unitCost m (digits p) ∧
    ((decode (Packing.source p q B) out).out = some none ↔
      ¬ ∃ b z, Rows p q B b z) := by
  obtain ⟨u,j,a,h,hp,ha,hd,hb'⟩ := reply p q B e cert hf hb
  rw [hr] at h
  cases h
  rw [hp,hd]
  refine ⟨rfl,hb',?_⟩
  cases a with
  | none =>
    change ¬ contains_integral_point (K (number p q) (systemRows p q B)) at ha
    rw [system_iff] at ha
    exact iff_of_true rfl ha
  | some t =>
    have hc : call p q B e = some (some t,k) := by simp [call,hr,hp]
    obtain ⟨b,z,r,_⟩ := Writeback.call_origin p hc
    simp [show ∃ b z, Rows p q B b z from ⟨b,z,r⟩]

end CuttingStockProblem.Cells820.SearchDecode
