/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yin Liu
-/

import Book.Lemma_9

open Filter Topology Asymptotics QConvergence
noncomputable section
namespace BFGS

def SexticRun (R : ℝ) (ω : ℝ → ℝ) (x : ℕ → Space 2) : Prop :=
  Run sextic x R ∧
  ((fun k => error x 0 (k + 2)) =o[atTop] (fun k => error x 0 k ^ 4)) ∧
  ∃ s : ℕ → ℕ, StrictMono s ∧
    Tendsto (fun i => error x 0 (s i + 1) / (error x 0 (s i) * ω (error x 0 (s i)))) atTop atTop ∧
    Tendsto (fun i => error x 0 (s i + 2) / (error x 0 (s i) ^ 4 * ω (error x 0 (s i)))) atTop atTop

/-- Theorem 10. Both divergence claims use the same subsequence. -/
def Theorem10 : Prop :=
  Objective sextic ∧ ∀ R : ℝ, 0 < R → ∀ ω, Modulus ω → ∃ x, SexticRun R ω x

theorem sextic_construction (R : ℝ) (hr : 0 < R)
    (ω : ℝ → ℝ) (hw : Modulus ω) :
    ∃ x, SexticRun R ω x ∧ Geometry sextic x ⊤ := by
  obtain ⟨N, C, h⟩ := Sextic.lemma9 hr
  obtain ⟨m, hm, hg⟩ := Sextic.schedule N hw.2
  obtain ⟨x, t, ha, ht, _, hx⟩ := h m hg.1 hm.ge
  have hp : Sextic.Pairs (error x 0) t m := by
    rw [show error x 0 = fun k => ‖x k‖ by funext k; simp [error]]
    exact ha.pairs
  have hn (k : ℕ) : x k ≠ 0 := norm_pos_iff.mp (ha.pairs.positive k)
  exact ⟨x, ⟨⟨ha.pairs.positive 0, ha.inside, hn, ht, hx, Eventually.of_forall hn, hp.rates.1⟩,
    hp.rates.2, hp.both hg hw.1⟩, ha.geometry⟩

theorem theorem10 : Theorem10 := by
  refine ⟨Sextic.objective, ?_⟩
  intro R hr ω hw
  obtain ⟨x, hx, _⟩ := sextic_construction R hr ω hw
  exact ⟨x, hx⟩

end BFGS
