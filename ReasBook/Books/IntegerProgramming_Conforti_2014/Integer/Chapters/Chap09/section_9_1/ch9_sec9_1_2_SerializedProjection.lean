/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_RoutedBudget
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_EmitSystem

/-! Emit each nonterminal system and feed its actual returned bits to the
next elimination. Counts include these emissions and the routed subcalls.
Host table assembly, word preparation, decoding, list operations and control
are outside this instruction subtotal. -/

namespace FlatnessBits.SerializedProjection
open Polynomial

def first : {n : ℕ} → Projection.System (n + 1) → Option (Projection.System 1 × ℕ)
  | 0, s => some (s, 0)
  | n + 1, s => do
    let (xs, a) ← EmitSystem.run ⟨s.m, n + 2, s.A, s.b⟩
    let (z, t) ← RoutedTable.step (n + 1) xs
    let (v, u) ← first z
    return (v, a + t + u)

def emissionLimit : {n : ℕ} → Projection.System (n + 1) → ℕ
  | 0, _ => 0
  | _ + 1, s => 30 * (system s.A s.b).length + emissionLimit (Projection.step s.A s.b)

theorem emission_poly (n : ℕ) (r k : Polynomial ℕ) :
    ∃ p : Polynomial ℕ, ∀ (x : ℕ) (s : Projection.System (n + 1)),
      s.m ≤ r.eval x → Projection.Fits s (k.eval x) → emissionLimit s ≤ p.eval x := by
  induction n generalizing r k with
  | zero => exact ⟨0, fun _ _ _ _ ↦ by simp [emissionLimit]⟩
  | succ n ih =>
    obtain ⟨p, hp⟩ := ih (r * r + r) (8 * (k + 1) + 1)
    refine ⟨30 * (5 * (r * (C (n + 2) * k + k)) + C (2 * (n + 2).size + 2)) + p, ?_⟩
    intro x s hr hk
    have hr' := (Projection.row_count s.A).trans (Nat.add_le_add (Nat.mul_le_mul hr hr) hr)
    have ht := hp x (Projection.step s.A s.b)
      (by simpa only [eval_add, eval_mul] using hr')
      (by simpa only [eval_add, eval_mul, eval_ofNat, eval_one] using ProjectionEntry.next s _ hk)
    rw [emissionLimit, eval_add, eval_mul, eval_ofNat]
    refine Nat.add_le_add (Nat.mul_le_mul_left _ ?_) ht
    simp only [eval_add, eval_mul, eval_ofNat, eval_C]
    have ha := (FlagProjection.fitted s _ hk).trans (Nat.mul_le_mul_right _ hr)
    exact (size_bounds s.A s.b).2.trans
      (by rw [Nat.add_assoc]; exact Nat.add_le_add_right (Nat.mul_le_mul_left _ ha) _)

private theorem feed {α β : Type} {x : Option α} {a : α} {f : α → Option β} {b : Option β}
    (h : x = some a) (e : f a = b) : (x >>= f) = b := by rw [h]; exact e

private theorem sequence_ok {n : ℕ}
    (s : Projection.System (n + 1 + 1)) (z : Projection.System (n + 1))
    (v : Projection.System 1) (a t u : ℕ) (xs : Bits)
    (ha : EmitSystem.run ⟨s.m, n + 2, s.A, s.b⟩ = some (xs, a))
    (ht : RoutedTable.step (n + 1) xs = some (z, t)) (hu : first z = some (v, u)) :
    first s = some (v, a + t + u) := by
  rw [first]
  refine feed ha ?_
  refine feed ht ?_
  refine feed hu ?_
  rfl

theorem first_spec {n : ℕ} (s : Projection.System (n + 1)) :
    ∃ t, first s = some (Projection.first s, t) ∧
      t ≤ ReducedProjection.cost s + RoutedTable.extra s + emissionLimit s := by
  induction n with
  | zero => exact ⟨0, rfl, by simp [ReducedProjection.cost, RoutedTable.extra, emissionLimit]⟩
  | succ n ih =>
    obtain ⟨a, ha, he⟩ := EmitSystem.linear ⟨s.m, n + 2, s.A, s.b⟩
    change EmitSystem.run ⟨s.m, n + 1 + 1, s.A, s.b⟩ = some (system s.A s.b, a) at ha
    change a ≤ 30 * (system s.A s.b).length at he
    obtain ⟨t, ht, hb⟩ := RoutedTable.step_spec s.A s.b
    obtain ⟨u, hu, hc⟩ := ih (Projection.step s.A s.b)
    refine ⟨a + t + u, ?_, ?_⟩
    · rw [Projection.first]
      exact sequence_ok s _ _ a t u (system s.A s.b) ha ht hu
    rw [ReducedProjection.cost, ReducedProjection.stepCost, RoutedTable.extra, emissionLimit]
    clear ha ht hu
    omega

theorem first_bound (n : ℕ) (r k : Polynomial ℕ) :
    ∃ p : Polynomial ℕ, ∀ (x : ℕ) (s : Projection.System (n + 1)),
      s.m ≤ r.eval x → Projection.Fits s (k.eval x) →
      ∃ t w, first s = some (Projection.first s, t) ∧ Projection.Fits (Projection.first s) w ∧
        t + ProjectionPolynomial.terminal (Projection.first s) w ≤ p.eval x := by
  obtain ⟨p, hp⟩ := RoutedTable.extra_bound n r k
  obtain ⟨q, hq⟩ := emission_poly n r k
  refine ⟨ReductionBudget.transform (ProjectionPolynomial.envelope n r k) + p + q, ?_⟩
  intro x s hr hk
  obtain ⟨t, ht, hc⟩ := first_spec s
  obtain ⟨w, hw, hb⟩ := ProjectionPolynomial.bound s x r k hr hk
  have hu := ReductionBudget.transfer (ReducedProjection.covers s) hb
  have he := hp x s hr hk
  refine ⟨t, w, ht, hw, ?_⟩
  have := hq x s hr hk
  rw [eval_add, eval_add]
  omega

variable {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ) (d : Fin n → ℤ)

def project := first (WordProjection.graph A b d)

theorem certified (n : ℕ) : ∃ p : Polynomial ℕ, ∀ {m : ℕ}
    (U : Matrix (Fin m) (Fin n) ℚ) (v : Fin m → ℚ) (c : Fin n → ℤ),
    ∃ t w, project U v c = some (Projection.project U v c, t) ∧
      Projection.Fits (Projection.project U v c) w ∧
      t + ProjectionPolynomial.terminal (Projection.project U v c) w ≤
        p.eval (ProjectionPolynomial.size U v c) := by
  obtain ⟨p, hp⟩ := first_bound n (X + 2) (X + 3)
  refine ⟨p, ?_⟩
  intro m U v c
  apply hp (ProjectionPolynomial.size U v c) (WordProjection.graph U v c)
  · simp only [WordProjection.graph, eval_add, eval_X, eval_ofNat, ProjectionPolynomial.size,
      rational_linear_system_encoding_size]
    have := vector_size_ge v
    omega
  · simp only [eval_add, eval_X, eval_ofNat]
    exact Projection.graph_fits U v c

end FlatnessBits.SerializedProjection
