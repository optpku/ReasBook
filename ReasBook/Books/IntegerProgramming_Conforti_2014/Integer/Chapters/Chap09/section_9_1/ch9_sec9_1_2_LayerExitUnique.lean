/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_LayerExit

namespace FlatnessBits.LayerExitUnique
open LiftPath BranchTape LayerExit
variable {k : ℕ} {r : Residual k} {rs : Queue k}
variable {tail a b xs ys xs' ys' : Bits} {p q : Part k} {u v : ℕ}

theorem point {z : Fin r.s.n → ℤ} (ha : Direct r z a p) (hb : Direct r z b q) :
    a = b ∧ p = q := by
  obtain ⟨_, c, hc, rfl⟩ := ha
  obtain ⟨_, d, hd, rfl⟩ := hb
  obtain ⟨rfl, rfl⟩ := LayerFuel.unique hc hd
  exact ⟨rfl, rfl⟩

theorem early {d : Fin r.s.n → ℤ}
    (ha : Children r tail d a p) (hb : Children r tail d b q) :
    a = b ∧ p = q := by
  obtain ⟨vs, i, w, c, hi, hw, _, _, _, hc, rfl⟩ := ha
  obtain ⟨zs, j, l, e, hj, hl, _, _, _, he, rfl⟩ := hb
  rw [hi] at hj
  cases hj
  rw [hw] at hl
  cases hl
  obtain ⟨rfl, rfl⟩ := LayerReadout.fixed hc he
  exact ⟨rfl, rfl⟩

theorem unique (h : Account r rs a xs ys u p) (g : Account r rs b xs' ys' v q) :
    xs = xs' ∧ ys = ys' ∧ u = v ∧ a = b ∧ p = q := by
  obtain ⟨hx, ⟨_, hw⟩, ha⟩ := h
  obtain ⟨hx', ⟨_, hw'⟩, hb⟩ := g
  rw [hx] at hx'
  cases hx'
  rw [hw] at hw'
  cases hw'
  refine ⟨rfl, rfl, rfl, ?_⟩
  rcases ha with ⟨z, rfl, hz⟩ | ⟨d, rfl, hd⟩ <;>
    rcases hb with ⟨x, he, hx⟩ | ⟨y, he, hy⟩
  · have e : z = x := Subtype.ext (vector_injective (List.cons.inj he).2)
    subst x
    exact point hz hx
  · cases he
  · cases he
  · have e : d = y := Subtype.ext (vector_injective (List.cons.inj he).2)
    subst y
    exact early hd hy

end FlatnessBits.LayerExitUnique
