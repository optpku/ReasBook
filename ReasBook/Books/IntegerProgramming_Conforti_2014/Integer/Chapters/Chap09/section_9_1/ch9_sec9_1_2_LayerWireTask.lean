/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_LayerWireRun

namespace FlatnessBits.LayerWireTask
open Binary BranchSearch Polynomial
open DescentControl (Eligible)
open ProjectionPolynomial (size)
variable {m n : ℕ}
open LayerWireRun
open DescentShared (raw)
open DescentJobs (jobs)

def prepare (n : ℕ) := launch n (DescentShared.machine n)

/-- For any number of constraints and either kind of selected direction,
the only runtime argument is the combined direction and system word. -/
theorem prepared (n : ℕ) : ∃ p : Polynomial ℕ, ∀ {m : ℕ}
    (A : Matrix (Fin m) (Fin (n+1)) ℚ) (b : Fin m → ℚ),
    IsCompact (rational_matrix_polyhedron A b) → ∀ d, Eligible A b d →
    ∃ t, prepare n (DirectionBits.input A b d) = some (jobs A b d,t) ∧
      (jobs A b d).length < t ∧ t ≤ p.eval (size A b d) := by
  obtain ⟨p,hp⟩ := charged n (DescentShared.machine n)
  exact ⟨p,fun {_} A b hc d hd => hp A b hc d hd _ (DescentShared.ready A b hc d hd).1⟩

def partition := launch 0 DescentCost.bottom
def decideLine := launch 0 DescentDecision.decideTape

theorem partition_ok : ∃ p : Polynomial ℕ, ∀ {m : ℕ}
    (A : Matrix (Fin m) (Fin 1) ℚ) (b : Fin m → ℚ),
    IsCompact (rational_matrix_polyhedron A b) →
    ∀ d : FlatDirectionCertificate (rational_matrix_polyhedron A b),
    ∃ vs t, LayerImages.ready vs ∧ LayerSlices.distinct vs ∧
      FrontierFinish.region vs = points A b ∧
      partition (DirectionBits.input A b d.val) = some (PortProject.packets vs,t) ∧
      (PortProject.packets vs).length < t ∧ t ≤ p.eval (size A b d.val) := by
  obtain ⟨p,hp⟩ := charged 0 DescentCost.bottom
  obtain ⟨_,hs⟩ := LayerSlices.certified 0
  refine ⟨p,?_⟩
  intro m A b hc d
  obtain ⟨vs,_,he,hr,hd,hu,_⟩ := hs A b hc d
  obtain ⟨t,ht⟩ := hp A b hc d.val (.inr ⟨d,rfl⟩) _ (DescentCost.bottom_ok A b hc d he)
  exact ⟨vs,t,hr,hd,hu,ht⟩

theorem decision : ∃ p : Polynomial ℕ, ∀ {m : ℕ}
    (A : Matrix (Fin m) (Fin 1) ℚ) (b : Fin m → ℚ),
    IsCompact (rational_matrix_polyhedron A b) → ∀ d, Eligible A b d →
    ∃ ok t, decideLine (DirectionBits.input A b d) = some ([ok],t) ∧
      (ok = true ↔ contains_integral_point (rational_matrix_polyhedron A b)) ∧
      t ≤ p.eval (size A b d) := by
  obtain ⟨p,hp⟩ := charged 0 DescentDecision.decideTape
  obtain ⟨_,hs⟩ := DescentDecision.decision
  refine ⟨p,?_⟩
  intro m A b hc d hd
  obtain ⟨ok,u,hu,he,_⟩ := hs A b hc d hd
  obtain ⟨t,ht,_,hb⟩ := hp A b hc d hd [ok] ⟨u,hu⟩
  exact ⟨ok,t,ht,he,hb⟩

end FlatnessBits.LayerWireTask
