/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap08.section_8_4.ch8_sec8_4_theorem_8_20.Combined.Output
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap08.section_8_4.ch8_sec8_4_theorem_8_20.Review.JobsBound
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap08.section_8_4.ch8_sec8_4_theorem_8_20.Windows.Wire

/-! Test the new composition independently of the count for the old job list.
The generator queries the product of the item and slack intervals even
when the balance equation will rule out a pair. -/
namespace CuttingStockProblem.Cells820.Combined
open Review

lemma active_lower (n : ℕ) : n+1 ≤ (Windows.active (wide n)).length := by
  let xs := Windows.active (wide n)
  have hit (j : Fin (n+1)) : ∃ a ∈ xs.toFinset, (widen (wide n) a).1.1 = j.val := by
    let s : (wide n).Roll := ⟨fun _ => 3*2^j.val - 3, by
      rw [mem_cutting_patterns_iff]
      simp only [wide,Fin.sum_univ_one,one_mul]
      exact (Nat.sub_le _ _).trans (Nat.mul_le_mul_left 3
        (Nat.pow_le_pow_right (by decide) (Nat.le_of_lt_succ j.isLt)))⟩
    obtain ⟨a,ha⟩ := bounded_label (wide n) s (some 0)
    refine ⟨a,List.mem_toFinset.mpr ((Windows.active_iff _ _).mpr
      ⟨_,Windows.coord_bound _ s (some 0),ha.symm⟩),?_⟩
    rw [ha]
    change ((3*2^j.val-3+3)/3).log2 = j.val
    have hp : 3 ≤ 3*2^j.val := Nat.le_mul_of_pos_right _ (by positivity)
    rw [Nat.sub_add_cancel hp,Nat.mul_div_cancel_left _ (by decide)]
    exact (Nat.log2_eq_iff (by positivity)).mpr
      ⟨le_rfl,Nat.pow_lt_pow_right Nat.one_lt_two (by omega)⟩
  choose a ha hj using hit
  let f : Fin (n+1) → ↥xs.toFinset := fun j => ⟨a j,ha j⟩
  have inj : Function.Injective f := by
    intro i j e
    have eq : a i = a j := congrArg Subtype.val e
    exact Fin.ext ((hj i).symm.trans (eq ▸ hj j))
  have h : n+1 ≤ xs.toFinset.card := by
    simpa only [Fintype.card_fin,Fintype.card_coe] using Fintype.card_le_of_injective f inj
  exact h.trans (List.toFinset_card_le xs)

theorem generated_cost {m : ℕ} (p : CuttingStockProblem m) (e : Bank m) (ok : Certified e)
    {bits b s k} (h : serialize p e = some (bits,b,s,k)) :
    b.calls = (Windows.active p).length^(m+1) ∧ 2 * b.calls ≤ b.instructions ∧
      b.sent = ((Windows.windows p).map (fun a => (Windows.payload p a).length)).sum ∧
      ∃ L, Windows.generate p (e (Windows.slot m)) = some (L,b) ∧
        b.received = b.calls + (L.map (Windows.pointSize p)).sum := by
  obtain ⟨L,c,hg,_,_,_,_,hm⟩ := Windows.generate_spec p _ (ok (Windows.slot m))
  simp only [serialize,run,hg,Option.bind_eq_bind,Option.bind_some] at h
  cases ht : Transfer.solve p e L with
  | none => simp [ht] at h
  | some r =>
    obtain ⟨u,v⟩ := r
    simp [ht] at h
    have hc : c = b := h.2.1
    rw [← hc]
    obtain ⟨hs,hr,_⟩ := Windows.wire_exact p _ (ok (Windows.slot m)) hg
    refine ⟨hm.1,?_,hs,L,hg,hr⟩
    have hi := (Windows.measured_le p _ _ hm).2.2.1
    omega

theorem window_exceeds (C c n : ℕ) (hn : C * 2^c + 1 ≤ n)
    (e : Bank 1) (ok : Certified e) {bits b s k}
    (h : serialize (wide n) e = some (bits,b,s,k)) :
    Fast820.limit (wide n) C c < b.calls ∧ b.calls ≤ b.instructions := by
  obtain ⟨hb,hi,_⟩ := generated_cost _ e ok h
  refine ⟨?_,by omega⟩
  rw [hb,Fast820.limit,Nat.mul_one]
  refine lt_of_le_of_lt (Nat.mul_le_mul_right _ (log_bound n)) ?_
  refine lt_of_lt_of_le ?_ (Nat.pow_le_pow_left (active_lower n) 2)
  nlinarith

/-- Counts only the instructions incurred before the budget search. Even
allowing a separate certified bank on each input cannot save this program. -/
theorem generator_not_product :
    ¬ ∃ C c : ℕ, ∀ p : CuttingStockProblem 1, ∃ e : Bank 1, ∃ bits b s k,
      Certified e ∧ serialize p e = some (bits,b,s,k) ∧
      b.instructions ≤ Fast820.limit p C c := by
  rintro ⟨C,c,h⟩
  obtain ⟨e,_,_,_,_,ok,hs,hb⟩ := h (wide (C * 2^c + 1))
  obtain ⟨hlt,hle⟩ := window_exceeds C c _ le_rfl e ok hs
  exact hlt.not_ge (hle.trans hb)

end CuttingStockProblem.Cells820.Combined
