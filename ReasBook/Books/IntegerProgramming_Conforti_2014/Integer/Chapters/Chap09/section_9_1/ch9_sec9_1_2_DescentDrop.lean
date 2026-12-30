/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_DescentReplay

/-! If the interior is empty, an outstanding full-dimensional problem
has strictly fewer variables, including after application of the box. -/
namespace FlatnessBits.DescentDrop
open LiftPath FixedDescent
open BranchSearch
variable {m n : ℕ} (A : Matrix (Fin m) (Fin (n + 1)) ℚ) (b : Fin m → ℚ)

theorem step (i : Fin m) (f : Runner m n) (xs : Bits) {r : Residual (n + 1)} {t : ℕ}
    (h : descend f A b i xs = some (some r, t)) : r.s.n < n+1 := by
  unfold descend at h
  obtain ⟨⟨⟨d, l, layer⟩, u⟩, _, ha⟩ := Option.bind_eq_some_iff.mp h
  dsimp only at ha
  split at ha
  · simp only [Option.pure_def, Option.some.injEq, Prod.mk.injEq, reduceCtorEq, false_and] at ha
  · obtain ⟨⟨⟨c, x⟩, e⟩, _, hx⟩ := Option.bind_eq_some_iff.mp ha
    obtain ⟨⟨⟨M, r'⟩, z⟩, _, hs⟩ := Option.bind_eq_some_iff.mp hx
    obtain ⟨⟨ys, v⟩, _, hb⟩ := Option.bind_eq_some_iff.mp hs
    obtain ⟨⟨a, w⟩, _, hc⟩ := Option.bind_eq_some_iff.mp hb
    have he := (Prod.mk.inj (Option.some.inj hc)).1
    obtain ⟨p, _, rfl⟩ := Option.map_eq_some_iff.mp he
    exact Nat.lt_succ_of_le p.path.dimension

theorem compact (hi : ¬ (interior (rational_matrix_polyhedron A b)).Nonempty)
    {r : Residual (n + 1)} {t : ℕ}
    (h : CompactDescent.run A b (system A b) = some (some r, t)) : r.s.n < n+1 := by
  obtain ⟨_, hp⟩ := RowClassification.detailed n
  obtain ⟨k, u, hu, _, hk⟩ := hp A b
  rw [CompactDescent.run, CompactDescent.advance, hu] at h
  change CompactDescent.after CompactDescent.run A b (system A b) k u = _ at h
  cases k with
  | empty => simp [CompactDescent.after] at h
  | unbounded => simp [CompactDescent.after] at h
  | full => exact (hi hk.2).elim
  | fixed i =>
    rw [CompactDescent.after] at h
    obtain ⟨⟨a, v⟩, hv, ha⟩ := Option.bind_eq_some_iff.mp h
    have he : a = some r := (Prod.mk.inj (Option.some.inj ha)).1
    subst a
    exact step A b i _ _ hv

theorem positive (hi : ¬ (interior (rational_matrix_polyhedron A b)).Nonempty)
    {r : Residual (n + 1)} {t : ℕ}
    (h : GlobalDescent.run A b (system A b) = some (some r, t)) : r.s.n < n+1 := by
  obtain ⟨_, hp⟩ := RowClassification.detailed n
  obtain ⟨k, u, hu, _, _⟩ := hp A b
  rw [GlobalDescent.run] at h
  by_cases he : k = .unbounded
  · rw [GlobalDescent.positive, hu] at h
    simp only [Option.bind_eq_bind, Option.bind_some, if_pos he] at h
    obtain ⟨_, _, _, _, _, hw, _⟩ := GlobalDescent.boxed_trace A b h
    exact compact _ _ (fun hi' ↦ hi (hi'.mono (interior_mono
      (BoxReduction.original A b (BoxReduction.radius A b))))) hw
  · exact compact A b hi ((GlobalDescent.same A b hu he).symm.trans h)

private theorem through {α β : Type} {x : Option α} {a : α} {f : α → Option β} {b : Option β}
    (h : x = some a) (e : (x >>= f) = b) : f a = b := by rw [h] at e; exact e

theorem strict {d : ℕ} (U : Matrix (Fin m) (Fin d) ℚ) (v : Fin m → ℚ)
    (hi : ¬ (interior (rational_matrix_polyhedron U v)).Nonempty)
    {r : Residual d} {t : ℕ}
    (h : DescentInput.run (system U v) = some (⟨d, .pending r⟩, t)) :
    0 < r.s.n ∧ r.s.n < d := by
  have hpos := (DescentInput.pending_spec U v h).1
  refine ⟨hpos, ?_⟩
  cases d with
  | zero => exact (Nat.not_lt.mpr r.path.dimension hpos).elim
  | succ n =>
    obtain ⟨_, hp⟩ := CanonicalInput.encoded
    obtain ⟨i, he, _⟩ := hp ⟨m, n + 1, U, v⟩
    simp only [SystemReader.Input.encode] at he
    obtain ⟨_, hq⟩ := GlobalDescent.certified (n+1)
    obtain ⟨a, u, hu, _, _⟩ := hq U v
    rw [DescentInput.run] at h
    have h₁ := through he h
    have h₂ := through hu h₁
    obtain ⟨⟨z, w⟩, hz, hw⟩ := Option.bind_eq_some_iff.mp h₂
    have hx : z = .pending r := eq_of_heq
      (Sigma.mk.inj (Prod.mk.inj (Option.some.inj hw)).1).2
    rw [hx] at hz
    cases a with
    | none => cases hz
    | some s =>
      by_cases e : s.s.n = 0
      · simp only [DescentResult.finish, if_pos e] at hz
        obtain ⟨_, _, hbad⟩ := Option.bind_eq_some_iff.mp hz
        simp only [Option.pure_def, Option.some.injEq, Prod.mk.injEq, reduceCtorEq, false_and] at hbad
      · simp only [DescentResult.finish, if_neg e, Option.pure_def, Option.some.injEq,
          Prod.mk.injEq, DescentResult.Result.pending.injEq] at hz
        rw [← hz.1]
        exact positive U v hi hu

end FlatnessBits.DescentDrop
