/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_PendingBranch

/-! Carry the textbook width bound through the filters, projection,
compact descent and path attachment to the actual list of pending tasks. -/
namespace FlatnessBits.BranchCount
open BranchSearch LiftPath
variable {m n k : ℕ}

private theorem through {α β : Type} {x : Option α} {a : α} {f : α → Option β} {b : Option β}
    (h : x = some a) (e : (x >>= f) = b) : f a = b := by rw [h] at e; exact e

theorem visit (c : Cut n) (ys : List (LayerBatch.Record n))
    {rs : List (Residual (n + 1))} {t : ℕ}
    (h : LayerFrontier.visit c ys = some (rs, t)) : rs.length ≤ ys.length := by
  induction ys generalizing rs t with
  | nil =>
    simp [LayerFrontier.visit] at h
    simp [← h.1]
  | cons y ys ih =>
    rw [LayerFrontier.visit] at h
    obtain ⟨⟨a, v⟩, _, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨zs, w⟩, hz, e⟩ := Option.bind_eq_some_iff.mp h
    have he : LayerImages.prepend (push c.D y.2.1 a) zs = rs :=
      (Prod.mk.inj (Option.some.inj e)).1
    rw [← he, List.length_cons]
    have hb := ih hz
    cases a <;> simp [LayerImages.prepend, push] <;> omega

theorem projection (A : Matrix (Fin m) (Fin (n + 1)) ℚ) (b : Fin m → ℚ)
    (hc : IsCompact (rational_matrix_polyhedron A b))
    (d : FlatDirectionCertificate (rational_matrix_polyhedron A b))
    {r : ProjectedLayers.Result n} {rs : List (Residual (n + 1))} {t u : ℕ}
    (hp : ProjectedLayers.run A b d.1 (system A b) = some (r, t))
    (hr : LayerFrontier.run r = some (rs, u)) : rs.length ≤ ProjectedLayers.cap n := by
  obtain ⟨_, hd⟩ := DirectionExtrema.certified n
  obtain ⟨_, he, _⟩ := hd A b d.1
  unfold DirectionBits.input at he
  rw [ProjectedLayers.run] at hp
  cases h : Projection.extrema A b d.1 with
  | none =>
    rw [h] at he
    have hx := through he hp
    have er : none = r := (Prod.mk.inj (Option.some.inj hx)).1
    subst r
    have ez : [] = rs := (Prod.mk.inj (Option.some.inj hr)).1
    rw [← ez]
    exact Nat.zero_le _
  | some ends =>
    obtain ⟨l, v⟩ := ends
    obtain ⟨_, hb⟩ := LayerBatch.certified n
    obtain ⟨_, hw, _⟩ := hb A b d.1 l v
    rw [h] at he
    have hx := through he hp
    have hx := through hw hx
    let c := makeCut d.1 l v
    have er : some (c, LayerBatch.expected c A b c.levels) = r :=
      (Prod.mk.inj (Option.some.inj hx)).1
    subst r
    have hl : c.levels.length ≤ ProjectedLayers.cap n := by
      have hx := (Projection.branch_count A b hc d h).trans (Nat.le_ceil _)
      exact_mod_cast hx
    refine (visit c (LayerBatch.expected c A b c.levels) hr).trans ?_
    rw [LayerBatch.expected, List.length_map]
    exact (List.length_filter_le _ _).trans hl

theorem attach (A : Matrix (Fin m) (Fin (n + 1)) ℚ) (b : Fin m → ℚ)
    (path : LiftPath.Path (n + 1) k) (hc : IsCompact (rational_matrix_polyhedron A b))
    (d : FlatDirectionCertificate (rational_matrix_polyhedron A b))
    {rs : List (Residual k)} {t : ℕ}
    (h : AttachedFrontier.run A b path d.1 = some (rs, t)) : rs.length ≤ ProjectedLayers.cap n := by
  rw [AttachedFrontier.run] at h
  obtain ⟨⟨zs, u⟩, hz, he⟩ := Option.bind_eq_some_iff.mp h
  have er : zs.map (PathJoin.attach path) = rs := (Prod.mk.inj (Option.some.inj he)).1
  rw [← er, List.length_map]
  obtain ⟨i, hw, _⟩ := EmitSystem.linear ⟨m, n + 1, A, b⟩
  rw [SystemReader.Input.encode] at hw
  rw [ProjectedFrontier.run] at hz
  have hz := through hw hz
  obtain ⟨⟨y, v⟩, hp, hz⟩ := Option.bind_eq_some_iff.mp hz
  obtain ⟨⟨xs, t⟩, hr, e⟩ := Option.bind_eq_some_iff.mp hz
  have ex : xs = zs := (Prod.mk.inj (Option.some.inj e)).1
  exact ex ▸ projection A b hc d hp hr

theorem next (r : Residual k) (hc : IsCompact (rational_matrix_polyhedron r.s.A r.s.b))
    (hn : 0 < r.s.n) (d : FlatDirectionCertificate (rational_matrix_polyhedron r.s.A r.s.b))
    {rs : List (Residual k)} {t : ℕ}
    (h : BranchStep.run r d.1 = some (.next rs, t)) : rs.length ≤ ProjectedLayers.cap (r.s.n - 1) := by
  rw [BranchStep.run] at h
  obtain ⟨⟨zs, u⟩, hz, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨z, v⟩, _, he⟩ := Option.bind_eq_some_iff.mp h
  cases z with
  | some x =>
    have e : BranchStep.Result.found x = .next rs := (Prod.mk.inj (Option.some.inj he)).1
    contradiction
  | none =>
    have e : BranchStep.Result.next zs = .next rs := (Prod.mk.inj (Option.some.inj he)).1
    cases e
    obtain ⟨⟨m, j, A, b⟩, el, path⟩ := r
    cases j with
    | zero => exact False.elim (Nat.lt_irrefl _ hn)
    | succ n => exact attach A b path hc d hz

end FlatnessBits.BranchCount
