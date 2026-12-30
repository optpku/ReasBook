/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_RoutedFixed

/-! Detect the first nonzero row constant on the feasible set. The
running cursor starts at the original input and the first-true machine
consumes the computed mask. The raw scan has a bound even off the domain
on which the fixed-row selector is used. -/
namespace FlatnessBits.RoutedRows
open Polynomial
variable {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)

def scan (xs : Bits) := RowWalk.scan (RoutedFixed.test A b) m xs

theorem raw (n : ℕ) : ∃ p : Polynomial ℕ, ∀ {m : ℕ}
    (U : Matrix (Fin m) (Fin n) ℚ) (v : Fin m → ℚ), ∃ t,
    scan U v (system U v) = some ((List.finRange m).find? (WordRows.flag U v),t) ∧
      t ≤ p.eval (system U v).length := by
  obtain ⟨p,hp⟩ := RoutedFixed.certified n
  refine ⟨RowWalk.envelope p,?_⟩
  intro m U v
  have hm := (RowComparison.rows_le U v).trans (size_bounds U v).1
  obtain ⟨t,ht,hb⟩ := RowWalk.scan_spec (RoutedFixed.test U v) (system U v)
    (p.eval (system U v).length) (WordRows.flag U v) hm (hp U v)
  exact ⟨t,ht,hb.trans (RowWalk.dominates _ _ p hm)⟩

theorem scan_spec (n : ℕ) : ∃ p : Polynomial ℕ, ∀ {m : ℕ}
    (U : Matrix (Fin m) (Fin (n + 1)) ℚ) (v : Fin m → ℚ),
    IsCompact (rational_matrix_polyhedron U v) →
    (rational_matrix_polyhedron U v).Nonempty → ∃ t,
    scan U v (system U v) = some (BranchSearch.scan U v,t) ∧
      t ≤ p.eval (system U v).length := by
  obtain ⟨p,hp⟩ := raw (n+1)
  refine ⟨p,?_⟩
  intro m U v hc hne
  have he := (WordRows.execution U v).symm.trans (WordRows.scan_spec U v hc hne)
  rw [← (Prod.mk.inj (Option.some.inj he)).1]
  exact hp U v

def noFixed (xs : Bits) : Option (Bool × ℕ) := do
  if n = 0 then return (true,0)
  let (i,t) ← scan A b xs
  return (i.isNone,t)

theorem certified (n : ℕ) : ∃ p : Polynomial ℕ, ∀ {m : ℕ}
    (U : Matrix (Fin m) (Fin n) ℚ) (v : Fin m → ℚ),
    IsCompact (rational_matrix_polyhedron U v) →
    (rational_matrix_polyhedron U v).Nonempty → ∃ t,
    noFixed U v (system U v) = some (DomainTest.noFixed U v,t) ∧
      t ≤ p.eval (system U v).length := by
  cases n with
  | zero => exact ⟨0,fun _ _ _ _ ↦ ⟨0,rfl,Nat.zero_le _⟩⟩
  | succ n =>
    obtain ⟨p,hp⟩ := scan_spec n
    refine ⟨p,?_⟩
    intro m U v hc hne
    obtain ⟨t,ht,hb⟩ := hp U v hc hne
    exact ⟨t,by simp [noFixed,ht,DomainTest.noFixed],hb⟩

end FlatnessBits.RoutedRows
