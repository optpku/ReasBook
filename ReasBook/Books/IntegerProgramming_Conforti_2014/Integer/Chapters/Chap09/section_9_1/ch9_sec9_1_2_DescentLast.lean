/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_DescentCost

namespace FlatnessBits.DescentLast
open DescentJobs DescentSplice BranchSearch LayerSlices Binary Polynomial
open LayerBatch (record mass expected)
variable {m n : ℕ}
open DescentShared (raw)
open ProjectionPolynomial (size)
open DescentCost (bottom)
open FrontierFinish (region)

theorem charged (n : ℕ) (f : BitRoutine) : ∃ p : Polynomial ℕ, ∀ {m : ℕ}
    (A : Matrix (Fin m) (Fin (n+1)) ℚ) (b : Fin m → ℚ),
    IsCompact (rational_matrix_polyhedron A b) → ∀ d, DescentControl.Eligible A b d →
    ∀ y, f.Emits (raw A b d) y → ∃ t,
      run f.code (raw A b d) (f.fuel (raw A b d).length) = some (y,t) ∧
      y.length < t ∧ t ≤ p.eval (size A b d) := by
  obtain ⟨p,hp⟩ := DescentCost.certified n
  obtain ⟨q,hq⟩ := f.polynomial
  refine ⟨q.comp p,?_⟩
  intro m A b hc d hd y h
  obtain ⟨_,_,_,_,_,_,_,hb⟩ := hp A b hc d hd
  obtain ⟨t,ht,hl,hf⟩ := BitRoutine.measured h
  rw [← hq] at hf
  rw [eval_comp]
  exact ⟨t,ht,hl,hf.trans (evalMono q (by omega))⟩

theorem fixed : ∃ p : Polynomial ℕ, ∀ {m : ℕ}
    (A : Matrix (Fin m) (Fin 1) ℚ) (b : Fin m → ℚ),
    IsCompact (rational_matrix_polyhedron A b) → ∀ i, scan A b = some i →
    let d := FixedProjection.direction A i
    ∃ a t, LiftPath.Valid A b a ∧
      run bottom.code (raw A b d) (bottom.fuel (raw A b d).length) = some (packet a,t) ∧
      (packet a).length < t ∧ t ≤ p.eval (size A b d) := by
  obtain ⟨p,hp⟩ := charged 0 bottom
  obtain ⟨q,hq⟩ := CompactDescent.certified 0
  obtain ⟨_,hs⟩ := FixedDescent.bounded 0 q
  refine ⟨p,?_⟩
  intro m A b hc i hi d
  obtain ⟨a,_,he,ha,_⟩ := hs CompactDescent.run hq A b hc i hi
  have hd : DescentControl.Eligible A b d := .inl ⟨i,hi,rfl⟩
  have hh := BitRoutine.chain (DescentShared.ready A b hc d hd).1
    (DescentFixed.fixed DescentExit.leaf_ok A b i hc hi he)
  obtain ⟨t,ht⟩ := hp A b hc d hd _ hh
  exact ⟨a,t,ha,ht⟩

theorem partition : ∃ p : Polynomial ℕ, ∀ {m : ℕ}
    (A : Matrix (Fin m) (Fin 1) ℚ) (b : Fin m → ℚ),
    IsCompact (rational_matrix_polyhedron A b) →
    ∀ d : FlatDirectionCertificate (rational_matrix_polyhedron A b),
    let x := raw A b d.val
    ∃ vs t, LayerImages.ready vs ∧ distinct vs ∧ region vs = points A b ∧
      run bottom.code x (bottom.fuel x.length) = some (PortProject.packets vs,t) ∧
      (PortProject.packets vs).length < t ∧ t ≤ p.eval (size A b d.val) := by
  obtain ⟨p,hp⟩ := charged 0 bottom
  obtain ⟨_,hs⟩ := LayerSlices.certified 0
  refine ⟨p,?_⟩
  intro m A b hc d x
  obtain ⟨vs,_,he,hr,hd,hu,_⟩ := hs A b hc d
  obtain ⟨t,ht⟩ := hp A b hc d.val (.inr ⟨d,rfl⟩) _ (DescentCost.bottom_ok A b hc d he)
  unfold x
  exact ⟨vs,t,hr,hd,hu,ht⟩

end FlatnessBits.DescentLast
