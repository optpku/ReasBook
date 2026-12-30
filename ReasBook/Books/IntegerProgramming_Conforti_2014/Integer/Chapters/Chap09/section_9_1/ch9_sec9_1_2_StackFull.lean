/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_StackTraffic

namespace FlatnessBits.StackFull
open WireTraffic Polynomial
variable {m n : ℕ} (A : Matrix (Fin m) (Fin (n + 1)) ℚ) (b : Fin m → ℚ)

def state (y : Bits) : DescentResult.Result (n + 1) :=
  .pending ⟨⟨m, n + 1, A, b⟩, some y, .stop⟩

theorem classification (hi : (interior (rational_matrix_polyhedron A b)).Nonempty)
    (hk : IsCompact (rational_matrix_polyhedron A b)) :
    ∃ t, RowClassification.inspect A b (system A b) = some (.full, t) := by
  obtain ⟨_, h⟩ := RowClassification.detailed n
  obtain ⟨k, t, he, _, hc⟩ := h A b
  have hn := hi.mono interior_subset
  cases k with
  | empty => exact (hn.ne_empty hc).elim
  | unbounded => exact (hc.2 hk.isBounded).elim
  | full => exact ⟨t, he⟩
  | fixed i =>
    have e : BranchSearch.scan A b = some i := hc.2.2.1
    rw [DomainTest.scan_none A b hi hk] at e
    contradiction

theorem pending {y : Bits} {d t c r : ℕ}
    (hd : CanonicalInput.decode (system A b) = some (⟨m, n + 1, A, b⟩, d))
    (ht : RowClassification.inspect A b (system A b) = some (.full, t))
    (hr : StackRounding.solve A b = some (y, c, r)) :
    StackDescent.run (system A b) = some (⟨n + 1, state A b y⟩, d + (t + r)) := by
  let q : LiftPath.Residual (n + 1) := ⟨⟨m, n + 1, A, b⟩, some y, .stop⟩
  have hy : StackDescent.after StackDescent.compact A b (system A b) .full t =
      some (some q, t + r) := by
    unfold StackDescent.after
    exact Option.bind_eq_some_iff.mpr ⟨(y, c, r), hr, rfl⟩
  have hx : StackDescent.initial A b (system A b) = some (some q, t + r) := by
    simp only [StackDescent.initial]
    refine Option.bind_eq_some_iff.mpr ⟨(.full, t), ht, ?_⟩
    exact hy
  unfold StackDescent.run
  refine Option.bind_eq_some_iff.mpr ⟨(⟨m, n + 1, A, b⟩, d), hd, ?_⟩
  refine Option.bind_eq_some_iff.mpr ⟨(some q, t + r), hx, ?_⟩
  refine Option.bind_eq_some_iff.mpr ⟨(state A b y, d + (t + r)), ?_, rfl⟩
  rfl

theorem handoff (n : ℕ) : ∃ K : ℕ, ∀ {m : ℕ} (M : Matrix (Fin m) (Fin (n + 1)) ℚ)
    (v : Fin m → ℚ), (interior (rational_matrix_polyhedron M v)).Nonempty →
    IsCompact (rational_matrix_polyhedron M v) →
    ∃ y d t c r,
      CanonicalInput.decode (system M v) = some (⟨m, n + 1, M, v⟩, d) ∧
      RowClassification.inspect M v (system M v) = some (.full, t) ∧
      StackRounding.solve M v = some (y, c, r) ∧
      FrameRounding.Valid M v y ∧ c ≤ K ∧ 2 * y.length + 4 + 6 * ((n + 1) * (n + 1) + (n + 1)) ≤ r ∧
      StackDescent.run (system M v) = some (⟨n + 1, state M v y⟩, d + (t + r)) := by
  obtain ⟨_, K, bound⟩ := StackRounding.textbook (n + 1)
  refine ⟨K, ?_⟩
  intro m M v hi hk
  obtain ⟨t, ht⟩ := classification M v hi hk
  obtain ⟨_, hc⟩ := CanonicalInput.encoded
  obtain ⟨d, hd, _⟩ := hc ⟨m, n + 1, M, v⟩
  change CanonicalInput.decode (system M v) = _ at hd
  obtain ⟨ans, u, hu, _, hv⟩ := bound M v
  have h := (DomainTest.check_iff M v).mpr ⟨hi, hk⟩
  simp only [StackRounding.run, hd, Option.bind_eq_bind, Option.bind_some,
    ReducedDomain.execution, h, Bool.not_true, Bool.false_eq_true, if_false, Option.pure_def] at hu
  obtain ⟨⟨y, c, r⟩, hr, hu⟩ := Option.bind_eq_some_iff.mp hu
  simp only [Option.some.injEq, Prod.mk.injEq] at hu
  obtain ⟨rfl, rfl⟩ := hu
  exact ⟨y, d, t, c, r, hd, ht, hr, hv.1, hv.2, StackTraffic.solve M v hr, pending M v hd ht hr⟩

/-- At positive dimension the initial descent of a compact full-dimensional
system supplies the very same certificate to the queue. The output-stack
work and queue traffic occur in disjoint terms of the returned cost. -/
theorem execution (n : ℕ) : ∃ (p : Polynomial ℕ) (K : ℕ),
    ∀ {m : ℕ} (M : Matrix (Fin m) (Fin (n + 1)) ℚ) (v : Fin m → ℚ),
    (interior (rational_matrix_polyhedron M v)).Nonempty →
    IsCompact (rational_matrix_polyhedron M v) →
    ∃ y d t c r a u i l,
      CanonicalInput.decode (system M v) = some (⟨m, n + 1, M, v⟩, d) ∧
      RowClassification.inspect M v (system M v) = some (.full, t) ∧
      StackRounding.solve M v = some (y, c, r) ∧
      FrameRounding.Valid M v y ∧ c ≤ K ∧
      StackDescent.run (system M v) = some (⟨n + 1, state M v y⟩, d + (t + r)) ∧
      History (state M v y) a u i l ∧ l.length ≤ i + 1 ∧ i ≤ FrontierWeight.weight (n + 1) ∧
      TapeEnd.valid M v a ∧
      StackSearch.run (system M v) =
        some (TapeReplay.encode a, d + (t + r) + u + (WireWriter.witness a).2) ∧
      2 * y.length + 4 + 6 * ((n + 1) * (n + 1) + (n + 1)) ≤ r ∧
      6 * volume l + 17 * l.length + LiveSearch.charge (state M v y) ≤ u ∧
      d + (t + r) + u + (WireWriter.witness a).2 + (TapeReplay.encode a).length ≤
        p.eval (rational_linear_system_encoding_size M v) := by
  obtain ⟨p, hp⟩ := StackSearch.textbook (n + 1)
  obtain ⟨K, hK⟩ := handoff n
  refine ⟨p, K, ?_⟩
  intro m M v hi hk
  obtain ⟨y, d, t, c, r, hd, ht, hr, hv, hc, paid, hx⟩ := hK M v hi hk
  obtain ⟨e, w, a, u, i, l, he, hist, hl, hi', ha, hs, hu, hb⟩ := hp M v
  obtain ⟨eq, hw⟩ := Prod.mk.inj (Option.some.inj (he.symm.trans hx))
  have hres : e = state M v y := eq_of_heq (Sigma.mk.inj eq).2
  subst e w
  exact ⟨y, d, t, c, r, a, u, i, l, hd, ht, hr, hv, hc, hx, hist, hl, hi', ha, hs, paid, hu, hb⟩

end FlatnessBits.StackFull
