/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_StackSearch

/-! Each field added to the affine image is read and emitted once.
Account separately for its two terminal instructions. -/
namespace FlatnessBits.StackTraffic
open StackAppend

def Paid (f : Writer) (k : ℕ) := ∀ (a b : Bits) (t : ℕ),
  f a = some (b, t) → 2 * b.length + 2 * k ≤ 2 * a.length + t

theorem of_runs {f : Writer} {xs : Bits} {t k : ℕ} (h : Runs f xs t)
    (ht : 2 * xs.length + 2 * k ≤ t) : Paid f k := by
  intro a b u he
  rw [h] at he
  cases he
  rw [List.length_append, List.length_reverse]
  omega

theorem pair {f g : Writer} {j k : ℕ} (hf : Paid f j) (hg : Paid g k) :
    Paid (StackAppend.seq f g) (j + k) := by
  intro a b t h
  unfold StackAppend.seq at h
  obtain ⟨⟨x, u⟩, hx, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨y, v⟩, hy, h⟩ := Option.bind_eq_some_iff.mp h
  cases h
  have := hf _ _ _ hx
  have := hg _ _ _ hy
  omega

theorem block {n k : ℕ} (f : Fin n → Writer) (hf : ∀ i, Paid (f i) k) :
    Paid (collect n f) (n * k) := by
  induction n with
  | zero =>
    intro a b t he
    cases he
    simp
  | succ n ih =>
    rw [Nat.succ_mul, Nat.add_comm (n * k) k]
    exact pair (hf 0) (ih _ fun i ↦ hf i.succ)

theorem header (n : ℕ) : Paid (StackEmit.header n) 1 :=
  of_runs (StackEmit.header_exact n) (by unfold StackEmit.headerCost; omega)

theorem scalar (e : FractionExpr.Expr) : Paid (StackEmit.scalar e) 3 :=
  of_runs (StackEmit.execution e) (by unfold StackEmit.cost; omega)

theorem back {n : ℕ} (B W : Columns.Shape n) (u : Fin n → ℚ)
    (D : Columns.Shape n) (a : Fin n → ℚ) {y : Bits} {t : ℕ}
    (h : StackBack.back B W u D a = some (y, t)) :
    2 * y.length + 4 + 6 * (n * n + n) ≤ t := by
  unfold StackBack.back StackBack.close at h
  obtain ⟨⟨z, r⟩, hz, h⟩ := Option.bind_eq_some_iff.mp h
  cases h
  have hm := block (fun i ↦ collect n fun j ↦ StackEmit.scalar (WordBackMap.entry W D i j))
    (fun i ↦ block _ fun j ↦ scalar _)
  have hv := block (fun i ↦ StackEmit.scalar (WordBackMap.coord B u a i)) (fun _ ↦ scalar _)
  have he := pair (pair (pair (header n) (header n)) hm) hv _ _ _ hz
  rw [List.length_reverse]
  simp only [List.length_nil, Nat.mul_zero, Nat.zero_add] at he
  ring_nf at he ⊢
  omega

theorem solve {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)
    {y : Bits} {c t : ℕ} (h : StackRounding.solve A b = some (y, c, t)) :
    2 * y.length + 4 + 6 * (n * n + n) ≤ t := by
  unfold StackRounding.solve at h
  obtain ⟨⟨⟨B, u⟩, ⟨D, a⟩, _, s⟩, _, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨W, r⟩, _, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨z, v⟩, hz, h⟩ := Option.bind_eq_some_iff.mp h
  cases h
  exact (back B W u D a hz).trans (Nat.le_add_left _ _)

end FlatnessBits.StackTraffic
