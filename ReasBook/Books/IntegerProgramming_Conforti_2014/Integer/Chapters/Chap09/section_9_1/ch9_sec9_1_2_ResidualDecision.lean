/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_ResidualSearch

/-! Original bit input and the witness convention of Exercise 9.10.
The dimension comes from the decoded system. Evaluating the dimension
dependent counter constant is host work. For fixed dimension the same
execution is obtained by specializing the constant in advance. -/
namespace FlatnessBits.ResidualDecision
open Polynomial TapeEnd
variable {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)

def run (xs : Bits) : Option (Bits × ℕ) := do
  let (⟨k,e⟩,t) ← DescentInput.run xs
  let (a,u) ← ResidualSearch.resume k e
  let (ys,w) := QueueWitness.emit a
  return (ys,t+u+w)

theorem specialized : run (system A b) = ResidualSearch.search n (system A b) := by
  obtain ⟨_,hp⟩ := DescentInput.textbook n
  obtain ⟨e,t,ht,_⟩ := hp A b
  rw [run,ResidualSearch.search,ht]
  rfl

theorem certified (k : ℕ) : ∃ p : Polynomial ℕ, ∀ {j : ℕ}
    (M : Matrix (Fin j) (Fin k) ℚ) (v : Fin j → ℚ),
    ∃ a t, run (system M v) = some (TapeReplay.encode a,t) ∧ valid M v a ∧
      (TapeReplay.encode a).length < t ∧
      t + (TapeReplay.encode a).length ≤ p.eval (rational_linear_system_encoding_size M v) := by
  obtain ⟨p,hp⟩ := ResidualSearch.from_input k
  refine ⟨p,?_⟩
  intro j M v
  obtain ⟨a,t,ht,ha,hb⟩ := hp M v
  rw [specialized]
  refine ⟨a,t,ht,ha,?_,hb⟩
  obtain ⟨_,hd⟩ := DescentInput.textbook k
  obtain ⟨e,u,hu,_⟩ := hd M v
  obtain ⟨_,hf⟩ := ResidualSearch.process k
  obtain ⟨z,w,hw,_⟩ := hf M v hu
  obtain ⟨v,hv,hv',_⟩ := QueueWitness.written z
  have he : (TapeReplay.encode z,u+w+v) = (TapeReplay.encode a,t) := by
    rw [ResidualSearch.search,hu] at ht
    simpa only [Option.bind_eq_bind,Option.bind_some,hw,hv,Option.pure_def,
      Option.some.injEq] using ht
  rw [← (Prod.mk.inj he).1,← (Prod.mk.inj he).2]
  omega

theorem malformed (xs : Bits) : run xs = none ↔ SystemReader.decode xs = none := by
  rw [← DescentInput.malformed]
  cases h : DescentInput.run xs with
  | none => simp [run,h]
  | some z =>
    obtain ⟨s,t,hs⟩ : ∃ s t, CanonicalInput.decode xs = some (s,t) := by
      cases he : CanonicalInput.decode xs with
      | none => simp [DescentInput.run,he] at h
      | some a => exact ⟨a.1,a.2,rfl⟩
    have hx := CanonicalInput.sound _ _ _ hs
    subst xs
    obtain ⟨m,n,A,b⟩ := s
    obtain ⟨_,hp⟩ := certified n
    obtain ⟨a,t,ht,_⟩ := hp A b
    rw [SystemReader.Input.encode,ht]
    simp

theorem negative_iff :
    (∃ t, run (system A b) = some ([true],t)) ↔
      ¬ contains_integral_point (rational_matrix_polyhedron A b) := by
  obtain ⟨_,hp⟩ := certified n
  obtain ⟨a,t,ht,ha,_⟩ := hp A b
  cases a with
  | none => exact iff_of_true ⟨t,ht⟩ ha
  | some x =>
    have hf : contains_integral_point (rational_matrix_polyhedron A b) :=
      contains_integral_point_iff.mpr ⟨x,ha⟩
    simp [ht,TapeReplay.encode,hf]

theorem witness (hf : contains_integral_point (rational_matrix_polyhedron A b)) :
    ∃! z : Fin n → ℤ, Int.cast ∘ z ∈ rational_matrix_polyhedron A b ∧
      ∃ t, run (system A b) = some (false :: vector z,t) := by
  obtain ⟨_,hp⟩ := certified n
  obtain ⟨a,t,ht,ha,_⟩ := hp A b
  cases a with
  | none => exact ((negative_iff A b).mp ⟨t,ht⟩ hf).elim
  | some x =>
    refine ⟨x,⟨ha,t,ht⟩,?_⟩
    rintro z ⟨_,u,hu⟩
    exact vector_injective (List.cons.inj (Prod.mk.inj (Option.some.inj
      (hu.symm.trans ht))).1).2

end FlatnessBits.ResidualDecision
