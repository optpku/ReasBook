/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_RowClassification
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_CanonicalInput

/-! A single bit-string interface for the trichotomy, including the
zero-dimensional leaf. A malformed word is distinct from every outcome. -/
namespace FlatnessBits.ClassifyInput
open Polynomial RowClassification SystemReader

def decideInput : (s : Input) → Bits → Option (Outcome s.m × ℕ)
  | ⟨_,0,A,b⟩,xs => do
    let (ok,t) ← SerializedDomain.check A b xs
    return (if ok then .full else .outside,t)
  | ⟨_,_+1,A,b⟩,xs => classify A b xs

def run (xs : Bits) : Option ((Σ m, Outcome m) × ℕ) := do
  let (s,t) ← CanonicalInput.decode xs
  let (a,u) ← decideInput s xs
  return (⟨s.m,a⟩,t+u)

def validFor : (s : Input) → Outcome s.m → Prop
  | ⟨_,0,A,b⟩,o => match o with
    | .fixed _ => False
    | .outside => rational_matrix_polyhedron A b = ∅
    | .full => rational_matrix_polyhedron A b = Set.univ
  | ⟨_,_+1,A,b⟩,o => valid A b o

theorem leaf {m : ℕ} (A : Matrix (Fin m) (Fin 0) ℚ) (b : Fin m → ℚ) :
    validFor ⟨m,0,A,b⟩ (if DomainTest.check A b then .full else .outside) := by
  by_cases h : (rational_matrix_polyhedron A b).Nonempty
  · obtain ⟨x,hx⟩ := h
    have hu : rational_matrix_polyhedron A b = Set.univ := by
      apply Set.eq_univ_of_forall
      intro y
      rwa [Subsingleton.elim y x]
    have hc : DomainTest.check A b = true := by
      rw [DomainTest.check_iff,hu,interior_univ]
      exact ⟨Set.univ_nonempty,isCompact_univ⟩
    rw [if_pos hc]
    exact hu
  · have hc : DomainTest.check A b ≠ true := fun he ↦
      h (((DomainTest.check_iff A b).mp he).1.mono interior_subset)
    rw [if_neg hc]
    exact Set.not_nonempty_iff_eq_empty.mp h

theorem decided (d : ℕ) : ∃ p : Polynomial ℕ, ∀ {m : ℕ}
    (A : Matrix (Fin m) (Fin d) ℚ) (b : Fin m → ℚ), ∃ a t,
    decideInput ⟨m,d,A,b⟩ (system A b) = some (a, t) ∧
      t ≤ p.eval (system A b).length ∧ validFor ⟨m,d,A,b⟩ a := by
  cases d with
  | zero =>
    obtain ⟨p,hp⟩ := SerializedDomain.certified 0
    refine ⟨p,?_⟩
    intro m A b
    obtain ⟨t,ht,hb⟩ := hp A b
    refine ⟨_,t,?_,hb,leaf A b⟩
    simp only [decideInput,ht,Option.bind_eq_bind,Option.bind_some,Option.pure_def]
  | succ n =>
    obtain ⟨p,hp⟩ := RowClassification.certified n
    refine ⟨p,?_⟩
    intro m A b
    obtain ⟨a,t,ht,hb,ha⟩ := hp A b
    exact ⟨a,t,ht,hb.trans (evalMono _ (size_bounds A b).1),ha⟩

theorem textbook (d : ℕ) : ∃ p : Polynomial ℕ, ∀ {m : ℕ}
    (A : Matrix (Fin m) (Fin d) ℚ) (b : Fin m → ℚ), ∃ a t,
    run (system A b) = some (⟨m,a⟩,t) ∧
      t ≤ p.eval (rational_linear_system_encoding_size A b) ∧ validFor ⟨m,d,A,b⟩ a := by
  obtain ⟨p,hp⟩ := CanonicalInput.encoded
  obtain ⟨q,hq⟩ := decided d
  refine ⟨(p+q).comp (5*X+C (2*d.size+2)),?_⟩
  intro m A b
  obtain ⟨t,ht,hb⟩ := hp ⟨m,d,A,b⟩
  obtain ⟨a,u,hu,hc,ha⟩ := hq A b
  refine ⟨a,t+u,?_,?_,ha⟩
  · simp only [Input.encode] at ht
    simp only [run,ht,hu,Option.bind_eq_bind,Option.bind_some,Option.pure_def]
  · rw [eval_comp]
    refine le_trans ?_ (evalMono (p+q) (x := (system A b).length) ?_)
    · rw [eval_add]
      exact Nat.add_le_add hb hc
    · simp only [eval_add,eval_mul,eval_X,eval_ofNat,eval_C]
      rw [← Nat.add_assoc]
      exact (size_bounds A b).2

theorem malformed (xs : Bits) : run xs = none ↔ SystemReader.decode xs = none := by
  rw [← CanonicalInput.agrees]
  cases he : CanonicalInput.decode xs with
  | none => simp [run,he]
  | some z =>
    obtain ⟨s,t⟩ := z
    have hx := CanonicalInput.sound _ _ _ he
    subst xs
    obtain ⟨m,d,A,b⟩ := s
    obtain ⟨_,hp⟩ := textbook d
    obtain ⟨a,u,hu,_⟩ := hp A b
    rw [Input.encode,hu]
    simp

end FlatnessBits.ClassifyInput
