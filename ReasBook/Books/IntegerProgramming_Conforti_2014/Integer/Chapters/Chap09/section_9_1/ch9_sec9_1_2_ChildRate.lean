/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_ChildBatch

namespace FlatnessBits.ChildBudget
open Polynomial ChildBatch ChildPacket QueueBuild
open QueueFields (Output)
open BranchTape
variable {k d : ℕ}

/-- Evaluation of the polynomial for preparing a word of at most eight
times the serialized size, including copying a nonempty parent. -/
def debit (l : ℕ) :=
  let x := 8*l
  x*(16*x*x+20*x+27)+25*l+12

theorem debit_eq (l : ℕ) : overhead.eval l = debit l := by
  simp only [overhead, ChildPrep.rowBound, limit, pair, eval_add, eval_mul, eval_ofNat,
    eval_X, eval_comp, debit]
  ring

def rate (k t : ℕ) := ReturnBound.rate k t + debit t + (ChildBatch.machine k).fuel (8*t+1)
def amp (k t : ℕ) := rate k t * t

theorem polynomial (k : ℕ) :
    ∃ p : Polynomial ℕ, ∀ l, p.eval l = rate k l := by
  obtain ⟨p, hp⟩ := ReturnBound.polynomial k
  obtain ⟨q, hq⟩ := (ChildBatch.machine k).polynomial
  exact ⟨p+overhead+q.comp (8*X+1), fun l ↦ by
    simp only [rate, eval_add, eval_ofNat, eval_mul, eval_comp, eval_X, eval_one, hp, hq, debit_eq]⟩

theorem mono (k : ℕ) {a b : ℕ} (h : a ≤ b) : rate k a ≤ rate k b := by
  obtain ⟨p, hp⟩ := polynomial k
  rw [← hp, ← hp];exact evalMono p h

theorem widen (k t : ℕ) : ReturnBound.amp k t ≤ amp k t :=
  Nat.mul_le_mul_right _ (by unfold rate;omega)

theorem super (k t u : ℕ) : amp k t + amp k u ≤ amp k (t+u) := by
  unfold amp
  rw [Nat.mul_add]
  exact Nat.add_le_add (Nat.mul_le_mul_right _ (mono k (Nat.le_add_right _ _)))
    (Nat.mul_le_mul_right _ (mono k (Nat.le_add_left _ _)))

theorem composition (k : ℕ) (f : Polynomial ℕ) :
    ∃ g : Polynomial ℕ, ∀ l, g.eval l = amp k (f.eval l) := by
  obtain ⟨p, hp⟩ := polynomial k
  exact ⟨p.comp f * f, fun l ↦ by rw [eval_mul, eval_comp, hp, amp]⟩

theorem timed (p : Output) (rs : Queue d) (hn : rs = [] → p.1 = []) (ht : p.2 ≤ 2 * p.1.length + 1)
    (h : PackedLeaf.Valid k (assembled p.1 rs)) :
    ∃ y t c, FrameCursor.scan k (assembled p.1 rs) h = some (y, t) ∧
      process k (prepare p rs) = some (PackedLeaf.package (assembled p.1 rs) y, c) ∧
      (QueueReturn.wire (PackedLeaf.package (assembled p.1 rs) y)).length < c ∧
      c ≤ rate k (assembled p.1 rs).length := by
  obtain ⟨y, t, hs, he⟩ := emitted p.1 rs h
  obtain ⟨u, hu, hl, hb⟩ := IndexedCode.measured he
  obtain ⟨hw, hc⟩ := prepared p rs hn ht
  obtain ⟨f, hf⟩ := (ChildBatch.machine k).polynomial
  have hsize : (input p.1 rs).length ≤ 8*(assembled p.1 rs).length+1 := size p.1 rs hn
  have hfuel := evalMono f hsize
  rw [hf, hf] at hfuel
  rw [debit_eq] at hc
  refine ⟨y, t, (prepare p rs).2+u+1, hs, ?_, by omega, ?_⟩
  · simp only [process, hw, hu, Option.bind_eq_bind, Option.bind_some, QueueReturn.extracted,
      Option.pure_def]
  · unfold rate
    omega

theorem compare (p : Output) (rs : Queue d) (hn : rs = [] → p.1 = []) (ht : p.2 ≤ 2 * p.1.length + 1)
    (a : Output) (h : PackedLeaf.Valid k a.1) (ha : a.1 = assembled p.1 rs)
    (hl : a.1.length < a.2) :
    ∃ y t c, (FrameCursor.scan k a.1 h).map (fun b ↦ (PackedLeaf.package a.1 b.1, a.2+b.2)) =
      some (y, t) ∧ process k (prepare p rs) = some (y, c) ∧ c ≤ amp k t := by
  obtain ⟨xs, v⟩ := a
  dsimp only at ha
  subst xs
  obtain ⟨y, t, c, hs, hc, _, hb⟩ := timed p rs hn ht h
  refine ⟨_, v+t, c, ?_, hc, ?_⟩
  · dsimp only at hs ⊢
    rw [hs];rfl
  · have hu : (assembled p.1 rs).length < v := hl
    exact (hb.trans (mono k (show (assembled p.1 rs).length ≤ v+t by omega))).trans
      (Nat.le_mul_of_pos_right _ (by omega : 0 < v+t))

end FlatnessBits.ChildBudget
