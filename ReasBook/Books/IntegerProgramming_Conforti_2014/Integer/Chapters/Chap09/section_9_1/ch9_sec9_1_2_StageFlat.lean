/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_ChildRecursion
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_theorem_9_10

namespace FlatnessBits.StageFlat
open BitRoutine Polynomial

def Correct (n : ℕ) (f : BitRoutine) :=
  ∀ {m : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ),
    (interior (rational_matrix_polyhedron A b)).Nonempty →
    IsCompact (rational_matrix_polyhedron A b) →
    ∃ c : Sum (IntegralPointCertificate (rational_matrix_polyhedron A b))
      (FlatDirectionCertificate (rational_matrix_polyhedron A b)),
      f.Emits (system A b) (encodeCertificate c)

def fuel (terms : List (ℕ × ℕ)) (l : ℕ) :=
  (terms.map fun a => a.1 * l ^ a.2).sum

theorem coefficients (p : Polynomial ℕ) :
    ∃ terms, ∀ l, p.eval l = fuel terms l := by
  induction p using Polynomial.induction_on' with
  | monomial n a =>
    exact ⟨[(a,n)],by intro l; simp [fuel,eval_monomial]⟩
  | add p q hp hq =>
    obtain ⟨u,hu⟩ := hp
    obtain ⟨v,hv⟩ := hq
    exact ⟨u ++ v,by intro l; rw [eval_add,hu,hv]; simp [fuel]⟩

theorem compiled {n : ℕ} (h : FixedDimensionFlatness n) :
    ∃ f : BitRoutine, Correct n f := by
  obtain ⟨s,hs⟩ := h
  let p := s.bound + s.bound * (8*(X+s.bound)+5) + 1
  obtain ⟨terms,ht⟩ := coefficients p
  let f : BitRoutine := ⟨ProgramChain.chain s.first.code s.second.code,
    fuel terms,⟨p,ht⟩⟩
  refine ⟨f,?_⟩
  intro m A b hi hc
  obtain ⟨c,he⟩ := hs A b hi hc
  refine ⟨c,?_⟩
  change Produces f.code (system A b) (encodeCertificate c) (fuel terms (system A b).length)
  rw [← ht]
  simp only [p,eval_add,eval_mul,eval_X,eval_ofNat,eval_one]
  exact ProgramChain.pipeline he

end FlatnessBits.StageFlat
