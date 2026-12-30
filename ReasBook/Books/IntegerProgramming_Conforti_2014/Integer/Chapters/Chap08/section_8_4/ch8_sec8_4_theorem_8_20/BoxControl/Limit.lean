/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap08.section_8_4.ch8_sec8_4_theorem_8_20.BoxControl.Pipeline

/-! The cost obstruction here is for this implementation, independent of
any cost assigned to the solver, external stages and communication. -/
namespace CuttingStockProblem.Cells820.BoxControl
open Review
variable {m : ℕ} (p : CuttingStockProblem m) {α : Type}

lemma gather_min (u : Ports p α) (e : Kernel) (as : List (Windows.Window p))
    {L : p.Plan} {r : Meter α} (h : gather p u e as = some (L,r)) :
    1 + 3*as.length + L.length ≤ r.steps := by
  induction as generalizing L r with
  | nil =>
    simp [gather] at h
    obtain ⟨rfl,rfl⟩ := h
    exact le_rfl
  | cons a as ih =>
    cases hi : invoke p u e a with
    | none => simp [gather,hi] at h
    | some v =>
      obtain ⟨s,b⟩ := v
      cases ht : gather p u e as with
      | none => simp [gather,hi,ht] at h
      | some w =>
        obtain ⟨t,c⟩ := w
        have hl := ih ht
        cases s <;> simp [gather,hi,ht] at h <;> obtain ⟨rfl,rfl⟩ := h <;>
          simp only [combine,List.length_cons] <;> omega

lemma run_min (u : Ports p α) (d : Control.Deck) (as : List (Windows.Window p))
    {L : p.Plan} {r : Meter α} (h : run p u d as = some (L,r)) :
    as.length ≤ r.steps := by
  cases ht : gather p u (Control.fetch (m+1) d).1 as with
  | none => simp [run,ht] at h
  | some w =>
    obtain ⟨t,c⟩ := w
    have hl := gather_min p u _ as ht
    simp [run,ht] at h
    obtain ⟨rfl,rfl⟩ := h
    simp only [Meter.tick]
    omega

theorem local_exceeds (C c n : ℕ) (hn : C*2^c+1 ≤ n)
    (u : Ports (wide n) α) (d : Control.Deck)
    {L : (wide n).Plan} {r : Meter α}
    (h : run (wide n) u d (Windows.windows (wide n)) = some (L,r)) :
    Fast820.limit (wide n) C c < r.steps := by
  refine lt_of_lt_of_le ?_ (run_min _ u d _ h)
  rw [Windows.windows_length,Fast820.limit,Nat.mul_one]
  refine lt_of_le_of_lt (Nat.mul_le_mul_right _ (log_bound n)) ?_
  refine lt_of_lt_of_le ?_ (Nat.pow_le_pow_left (Combined.active_lower n) 2)
  nlinarith

/-- Even with arbitrary ports and a deck chosen separately per input,
successful traversal of these lists alone exceeds the product bound. -/
theorem control_not_product (α : Type) :
    ¬ ∃ C c : ℕ, ∀ q : CuttingStockProblem 1,
      ∃ (u : Ports q α) (d : Control.Deck), ∃ L r,
        run q u d (Windows.windows q) = some (L,r) ∧ r.steps ≤ Fast820.limit q C c := by
  rintro ⟨C,c,h⟩
  obtain ⟨u,d,L,r,hr,hb⟩ := h (wide (C*2^c+1))
  exact (local_exceeds C c _ le_rfl u d hr).not_ge hb

theorem pipeline_not_product (α : Type) :
    ¬ ∃ C c : ℕ, ∀ q : CuttingStockProblem 1,
      ∃ (u : Ports q α) (d : Control.Deck), ∃ bits r s g k w,
        pipeline q u d (Windows.windows q) = some (bits,r,s,g,k,w) ∧
        r.steps ≤ Fast820.limit q C c := by
  rintro ⟨C,c,h⟩
  apply control_not_product α
  refine ⟨C,c,fun q => ?_⟩
  obtain ⟨u,d,bits,r,s,g,k,w,hp,hb⟩ := h q
  cases hr : run q u d (Windows.windows q) with
  | none => simp [pipeline,hr] at hp
  | some v =>
    obtain ⟨L,t⟩ := v
    cases he : Combined.Packed.enact q d (Assembly.build [q.demand 0] L).out with
    | none => simp [pipeline,hr,he] at hp
    | some z =>
      obtain ⟨(_|y),s',k'⟩ := z
      · simp [pipeline,hr,he] at hp
      · simp [pipeline,hr,he] at hp
        exact ⟨u,d,L,t,hr,hp.2.1.symm ▸ hb⟩

end CuttingStockProblem.Cells820.BoxControl
