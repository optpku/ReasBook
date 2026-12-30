/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap08.section_8_4.ch8_sec8_4_theorem_8_20.BoxDecode.Generate
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap08.section_8_4.ch8_sec8_4_theorem_8_20.Assembly.Power

namespace CuttingStockProblem.Cells820.BoxDecode
open BitRun FlatnessBits

variable {m : ℕ} (p : CuttingStockProblem m)

lemma row_values (s : p.Roll) :
    (row p s).map Binary.value = List.ofFn s.val := by
  simp only [row,Packing.vec,List.map_ofFn,Function.comp_def,Writeback.value_bits]

theorem row_injective : Function.Injective (row p) := by
  intro s t h
  have hv := congrArg (List.map Binary.value) h
  rw [row_values,row_values,List.ofFn_inj] at hv
  exact Subtype.ext hv

/-- The equality on output is directly usable as a rewrite for a caller
which already has a proof of parsing the same response. -/
theorem read_parse (e : Kernel) (a : Windows.Window p) (he : e.certified (m+1))
    (widths : Vec) (hw : widths.length = m) {out : Word} {k : ℕ}
    (hr : FlatnessBits.run e.code (Windows.payload p a)
      (e.fuel (Windows.payload p a).length) = some (out,k))
    {u : Option p.Roll} (hp : Windows.parse p a out = some u) :
    (read widths out).out = some (u.map (row p)) ∧
    (read widths out).steps = out.length + u.toList.length * (2*m+4) ∧
    (read widths out).steps ≤ perCall m p.fieldBits ∧
    (u = none ↔ ¬ ∃ s : p.Roll, label p s = Windows.target p a) ∧
    (∀ v, (read widths out).out = some (some v) →
      ∃! s : p.Roll, v = row p s ∧ p.fits s.val = true ∧ label p s = Windows.target p a) := by
  obtain ⟨t,ht,ha,ho,hs,hb⟩ := read_run p e a he widths hw hr
  have hut := Option.some.inj (ht.symm.trans hp)
  subst t
  refine ⟨ho,hs,hb,?_,?_⟩
  · cases u with
    | none => exact iff_of_true rfl ha
    | some s => exact iff_of_false (by simp) (fun h => h ⟨s,ha⟩)
  · intro v hv
    rw [ho] at hv
    cases u with
    | none => simp at hv
    | some s =>
      have hvs : row p s = v := Option.some.inj (Option.some.inj hv)
      exact ⟨s,⟨hvs.symm,(p.fits_iff _).mpr s.property,ha⟩,
        fun t ht => row_injective p (ht.1.symm.trans hvs.symm)⟩

lemma perCall_power (m w : ℕ) (hw : 1 ≤ w) :
    perCall m w ≤ (w+1)^(m+4) := by
  have hb : 2 ≤ w+1 := Nat.succ_le_succ hw
  calc
    _ ≤ (m+1)*(8*(w+1)) := by unfold perCall; nlinarith
    _ ≤ (w+1)^m*((w+1)^3*(w+1)) := by
      exact Nat.mul_le_mul (Assembly.lift_two m _ hb)
        (Nat.mul_le_mul_right _ (show 2^3 ≤ (w+1)^3 from Nat.pow_le_pow_left hb 3))
    _ = _ := by rw [← pow_succ,← pow_add]

theorem estimate_power (m w : ℕ) (hw : 1 ≤ w) :
    (estimate m).eval w ≤ (w+1)^((m+5)*(m+1)+(m+4)) := by
  rw [eval_estimate,pow_add]
  exact Nat.mul_le_mul (Assembly.tags_power m w hw) (perCall_power m w hw)

/-- For the existing bank interface no extra certificate is required.
These estimates apply only to reading replies and writing pattern bits. -/
theorem bank_spec (bank : Bank m) (ok : Certified bank) :
    ∃ L b, Windows.generate p (bank (Windows.slot m)) = some (L,b) ∧
      generate p (bank (Windows.slot m)) = some (L.map (row p),b,charge m b L.length) ∧
      Windows.Covers p L ∧ (L.map (label p)).Nodup ∧
      (∀ s : p.Roll, ∃ t ∈ L, label p t = label p s) ∧
      charge m b L.length ≤ 2*b.received + b.calls ∧
      charge m b L.length ≤ (p.fieldBits+1)^((m+5)*(m+1)+(m+4)) := by
  obtain ⟨L,b,h,hg,hc,_,hd,ha,_,hv,hp⟩ := generate_spec p _ (ok (Windows.slot m))
  exact ⟨L,b,h,hg,hc,hd,ha,hv,hp.trans (estimate_power _ _ (Nat.succ_pos _))⟩

end CuttingStockProblem.Cells820.BoxDecode
