/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_SearchRange
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_ExactSwap

namespace FlatnessBits.ChapterNineCost
open Binary Polynomial
variable {x y : Bits} {f t : ℕ}

theorem single {p : Program} (h : run p x f = some (y, t)) (k : ℕ) :
    run p x k = if t ≤ k then some (y, t) else none :=
  SwapRows.threshold h k

theorem pair {s : Pipeline} (h : s.runPair x f = some (y, t)) (k : ℕ) :
    s.runPair x k = if t ≤ k then some (y, t) else none := by
  obtain ⟨u,a,b,ha,hb,rfl,_⟩ := Pipeline.trace h
  have h₁ := single ha k
  by_cases hk : a ≤ k
  · rw [if_pos hk] at h₁
    have h₂ := single hb (k-a)
    by_cases he : a+b ≤ k
    · rw [if_pos (show b ≤ k-a by omega)] at h₂
      simp [Pipeline.runPair,h₁,h₂,he]
    · rw [if_neg (show ¬ b ≤ k-a by omega)] at h₂
      simp [Pipeline.runPair,h₁,h₂,he]
  · rw [if_neg hk] at h₁
    have he : ¬ a+b ≤ k := by omega
    simp [Pipeline.runPair,h₁,he]

theorem flatness (d : ℕ) : ∃ (s : Pipeline) (p : Polynomial ℕ), ∀ n ≤ d,
    PolytopeCorrect s n ∧ ∀ {m : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ),
      (interior (rational_matrix_polyhedron A b)).Nonempty →
      IsCompact (rational_matrix_polyhedron A b) →
      ∃ (c : Sum (IntegralPointCertificate (rational_matrix_polyhedron A b))
          (FlatDirectionCertificate (rational_matrix_polyhedron A b))) (u : ℕ),
        (encodeCertificate c).length < u ∧
        u ≤ p.eval (rational_linear_system_encoding_size A b) ∧
        ∀ k, s.runPair (system A b) k = if u ≤ k then some (encodeCertificate c,u) else none := by
  obtain ⟨s,p,h⟩ := SharpRange.pipeline d
  refine ⟨s,p,?_⟩
  intro n hn
  obtain ⟨_,_,hc,hr⟩ := h n hn
  refine ⟨hc,?_⟩
  intro m A b hi hb
  obtain ⟨c,u,hu,hl,hp⟩ := hr A b hi hb
  exact ⟨c,u,hl,hp,pair hu⟩

theorem search (d : ℕ) : ∃ (s : Solver) (q : Polynomial ℕ), ∀ n ≤ d,
    FeasibilityCorrect s n ∧ ∀ {m : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ),
      ∃ z u, ChildAnswers.Correct A b z ∧ z.length < u ∧
        u ≤ q.eval (rational_linear_system_encoding_size A b) ∧
        ∀ k, IndexedCode.evalCode s.code (system A b) k =
          if u ≤ k then some (z,u) else none := by
  obtain ⟨r,p,q,_,h⟩ := SearchRange.measured d
  refine ⟨⟨r.code,p⟩,q,?_⟩
  intro n hn
  obtain ⟨hc,hr⟩ := h n hn
  refine ⟨hc,?_⟩
  intro m A b
  obtain ⟨z,u,_,ht,hz,hl,hq⟩ := hr A b
  refine ⟨z,u,hz,hl,hq,?_⟩
  intro k
  rw [IndexedCode.exact_run]
  exact single ht k

end FlatnessBits.ChapterNineCost
