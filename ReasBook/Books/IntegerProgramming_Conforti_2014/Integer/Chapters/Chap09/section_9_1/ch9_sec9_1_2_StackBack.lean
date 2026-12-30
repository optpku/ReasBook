/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_StackEmit

/-! Return the affine image in one output stack. The row traversal
never constructs a list of serialized rows. -/
namespace FlatnessBits.StackBack
open StackEmit StackAppend WordBackMap Columns
open scoped Matrix

theorem collect_exact {n : ℕ} {α : Type} (f : Fin n → Writer) (v : Fin n → α)
    (enc : α → Bits) (cost : Fin n → ℕ) (h : ∀ i, Runs (f i) (enc (v i)) (cost i)) :
    Runs (collect n f) ((List.ofFn v).flatMap enc) (∑ i, cost i) := by
  induction n with
  | zero =>
    rw [List.ofFn_zero, Finset.univ_eq_empty, Finset.sum_empty]
    exact fun _ ↦ rfl
  | succ n ih =>
    rw [List.ofFn_succ, List.flatMap_cons, Fin.sum_univ_succ]
    exact sequence (h 0) (ih _ _ _ fun i ↦ h i.succ)

def close (f : Writer) : Option (Bits × ℕ) := do
  let (ys, u) ← f []
  return (ys.reverse, u)

theorem closed {f : Writer} {xs : Bits} {u : ℕ} (h : Runs f xs u) :
    close f = some (xs, u) := by simp [close, h []]

variable {n : ℕ} (B W : Shape n) (u : Fin n → ℚ) (D : Shape n) (a : Fin n → ℚ)

def back := close (StackAppend.seq (StackAppend.seq (StackAppend.seq (header n) (header n))
    (collect n fun i ↦ collect n fun j ↦ scalar (entry W D i j)))
    (collect n fun i ↦ scalar (coord B u a i)))

def cost := headerCost n + headerCost n +
  (∑ i, ∑ j, StackEmit.cost (entry W D i j)) +
  ∑ i, StackEmit.cost (coord B u a i)

theorem execution :
    back B W u D a = some (system (D * W) (u + B *ᵥ a), cost B W u D a) := by
  have hm := collect_exact (fun i ↦ collect n fun j ↦ scalar (entry W D i j))
    (fun i ↦ (D * W) i) rationals (fun i ↦ ∑ j, StackEmit.cost (entry W D i j)) (by
      intro i
      apply collect_exact (fun j ↦ scalar (entry W D i j)) ((D * W) i) rational
      intro j
      simpa only [entry_val] using StackEmit.execution (entry W D i j))
  have hv := collect_exact (fun i ↦ scalar (coord B u a i)) (u + B *ᵥ a) rational
    (fun i ↦ StackEmit.cost (coord B u a i)) (by
      intro i
      simpa only [coord_val] using StackEmit.execution (coord B u a i))
  exact closed (sequence (sequence (sequence (header_exact n) (header_exact n)) hm) hv)

theorem same {xs : Bits} {t : ℕ} (h : EmitExpression.back B W u D a = some (xs, t)) :
    ∃ s, back B W u D a = some (xs, s) ∧ t ≤ s ∧ s ≤ 3 * t := by
  simp only [EmitExpression.back, EmitBackMap.run, EmitNatural.execution _ _ le_rfl,
    Option.bind_eq_bind, Option.bind_some] at h
  obtain ⟨⟨y, r⟩, hy, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨z, l⟩, hz, h⟩ := Option.bind_eq_some_iff.mp h
  cases h
  obtain ⟨r', hr, lr, ur⟩ := collected (fun i ↦ collected
    (fun j ↦ StackEmit.same (entry W D i j))) hy
  obtain ⟨l', hl, ll, ul⟩ := collected (fun i ↦ StackEmit.same (coord B u a i)) hz
  obtain ⟨lh, uh⟩ := header_bound n
  exact ⟨_, closed (sequence (sequence (sequence (header_exact n) (header_exact n)) hr) hl),
    by omega, by omega⟩

end FlatnessBits.StackBack
