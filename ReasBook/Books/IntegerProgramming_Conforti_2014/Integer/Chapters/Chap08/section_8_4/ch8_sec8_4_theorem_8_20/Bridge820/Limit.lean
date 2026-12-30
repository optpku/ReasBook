/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap08.section_8_4.ch8_sec8_4_theorem_8_20.Bridge820.Joined

namespace CuttingStockProblem.Cells820.Bridge820
open BitRun Review

lemma collect_visits (x : Word) (widths : Vec) (e : Kernel) (ls : List BoxPacket.Ranges)
    {L r} (h : collect x widths e ls = some (L,r)) : ls.length ≤ r.steps := by
  induction ls generalizing L r with
  | nil => exact Nat.zero_le _
  | cons a ls ih =>
    cases hx : query x widths e a with
    | none => simp [collect,hx] at h
    | some z =>
      obtain ⟨s,b⟩ := z
      cases hy : collect x widths e ls with
      | none => simp [collect,hx,hy] at h
      | some y =>
        obtain ⟨t,c⟩ := y
        have hl := ih hy
        cases s <;> simp [collect,hx,hy] at h <;> obtain ⟨rfl,rfl⟩ := h <;>
          simp only [join,List.length_cons] <;> omega

theorem execute_visits (m : ℕ) (d : Control.Deck) (x : Word) {bits b}
    (h : execute m d x = some (bits,b)) :
    (TagBuild.run x).out.length ≤ b.steps := by
  cases hf : first m x (header x).out.1 d with
  | none => simp [execute,hf] at h
  | some z =>
    obtain ⟨rs,r,t⟩ := z
    cases he : search m x d (Assembly.build (header x).out.2 rs).out (header x).out.2 with
    | none => simp [execute,hf,he] at h
    | some y =>
      obtain ⟨(_|a),s,k,v⟩ := y
      · simp [execute,hf,he] at h
      simp [execute,hf,he] at h
      obtain ⟨rfl,rfl⟩ := h
      cases hc : collect x (header x).out.1 (Control.fetch (m+1) d).1 (TagBuild.run x).out with
      | none => simp [first,hc] at hf
      | some u =>
        obtain ⟨_,_⟩ := u
        have hl := collect_visits _ _ _ _ hc
        simp [first,hc] at hf
        obtain ⟨rfl,rfl,rfl⟩ := hf
        simp only [Bill.steps,BoxControl.metered,BoxControl.charged,BoxControl.Meter.tick]
        omega

/-- This traversal fails the printed deadline even if each input gets
a different deck. This says nothing about the existence of other programs. -/
theorem not_product :
    ¬ ∃ C c : ℕ, ∀ q : CuttingStockProblem 1, ∃ d bits b,
      execute 1 d (input q) = some (bits,b) ∧ b.steps ≤ Fast820.limit q C c := by
  rintro ⟨C,c,h⟩
  let n := C*2^c+1
  obtain ⟨d,bits,b,hr,hb⟩ := h (wide n)
  have hl := (execute_visits 1 d _ hr).trans hb
  rw [TagBuild.run_out,List.length_map,Windows.windows_length,Fast820.limit,Nat.mul_one] at hl
  apply hl.not_gt
  refine lt_of_le_of_lt (Nat.mul_le_mul_right _ (log_bound n)) ?_
  refine lt_of_lt_of_le ?_ (Nat.pow_le_pow_left (Combined.active_lower n) 2)
  unfold n
  nlinarith

end CuttingStockProblem.Cells820.Bridge820
