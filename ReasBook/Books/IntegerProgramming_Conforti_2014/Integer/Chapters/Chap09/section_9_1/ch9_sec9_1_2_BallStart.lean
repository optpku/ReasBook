/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_BallOutput

/-! A first pair of concentric balls for the rounding problem. The
certificate carries the initial exponent, so the ratio of radii has a
controlled logarithm. No bound by the dimension alone is used. -/
namespace FlatnessBits.BallStart
open BallOutput InitialBalls VertexMean FlatnessGeometry Polynomial
open Columns (Shape)
variable {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)

def run (xs : Bits) : Option (Option Output × ℕ) := do
  let s ← SystemReader.decode xs
  let (ok,t) ← WordDomain.check s.A s.b
  if !ok then return (none,t)
  let (o,u) ← construct s.A s.b
  return (some o,t+u)

theorem execution : run (system A b) =
    if DomainTest.check A b then some (some (out A b),WordDomain.cost A b + steps A b)
    else some (none,WordDomain.cost A b) := by
  have e : SystemReader.decode (system A b) = some ⟨m,n,A,b⟩ :=
    SystemReader.decode_encode ⟨m,n,A,b⟩
  cases h : DomainTest.check A b <;>
    simp [run,e,WordDomain.execution,h,BallOutput.execution]

def Valid (o : Output) : Prop :=
  ∃ (D B : Shape n) (a : Fin n → ℚ),
    SystemReader.decode o.1 = some ⟨n,n,D,a⟩ ∧
    SystemReader.decode o.2.1 = some ⟨n,n,B,a⟩ ∧
    IsUnit D.det ∧ IsUnit B.det ∧ D = ((2 : ℚ)^(3*o.2.2)) • B ∧
    VertexTest.realVec a ∈ interior (rational_matrix_polyhedron A b) ∧
    E D a ⊆ rational_matrix_polyhedron A b ∧ rational_matrix_polyhedron A b ⊆ E B a

theorem valid (hi : (interior (rational_matrix_polyhedron A b)).Nonempty)
    (hc : IsCompact (rational_matrix_polyhedron A b)) : Valid A b (out A b) := by
  refine ⟨small A b,large A b,center A b,
    SystemReader.decode_encode ⟨n,n,small A b,center A b⟩,
    SystemReader.decode_encode ⟨n,n,large A b,center A b⟩,?_,?_,
    relation A b,interior_mem A b hi hc,inner A b hi hc,outer A b hc⟩
  · exact nonsingular _ (by positivity)
  · exact nonsingular _ (by positivity)

theorem accepts : (∃ o t, run (system A b) = some (some o,t)) ↔
    (interior (rational_matrix_polyhedron A b)).Nonempty ∧
      IsCompact (rational_matrix_polyhedron A b) := by
  rw [execution,← DomainTest.check_iff]
  cases DomainTest.check A b <;> simp

theorem certified (d : ℕ) : ∃ p : Polynomial ℕ, ∀ {r : ℕ}
    (U : Matrix (Fin r) (Fin d) ℚ) (v : Fin r → ℚ),
    ∃ answer t, run (system U v) = some (answer,t) ∧
      t + answer.elim 0 length ≤ p.eval (system U v).length ∧
      match answer with
      | none => ¬ ((interior (rational_matrix_polyhedron U v)).Nonempty ∧
        IsCompact (rational_matrix_polyhedron U v))
      | some o => Valid U v o := by
  obtain ⟨p,hp⟩ := WordDomain.polynomial d
  obtain ⟨q,hq⟩ := BallOutput.polynomial d
  refine ⟨p + q.comp (C d + X),?_⟩
  intro r U v
  rw [execution,eval_add,eval_comp,eval_add,eval_C,eval_X]
  split
  · rename_i h
    obtain ⟨hi,hc⟩ := (DomainTest.check_iff U v).mp h
    refine ⟨_,_,rfl,?_,valid U v hi hc⟩
    rw [add_assoc]
    exact Nat.add_le_add (hp U v)
      ((hq U v).trans (evalMono _ (Nat.add_le_add_left (size_bounds U v).1 d)))
  · rename_i h
    refine ⟨_,_,rfl,?_,mt (DomainTest.check_iff U v).mpr h⟩
    exact Nat.add_le_add (hp U v) (Nat.zero_le _)

/-- A nonempty vertex list supplies a row whenever the dimension is
positive. This avoids silently charging one unit for each dimension
when only the binary representation of the dimension occurs in the input. -/
theorem dimension (hi : (interior (rational_matrix_polyhedron A b)).Nonempty)
    (hc : IsCompact (rational_matrix_polyhedron A b)) : n ≤ (system A b).length := by
  obtain ⟨y,hy⟩ := List.exists_mem_of_ne_nil _
    (VertexList.nonempty A b (hi.mono interior_subset) hc)
  obtain ⟨r,_,_⟩ := List.mem_map.mp hy
  by_cases hn : n = 0
  · omega
  let i := r ⟨0,Nat.pos_of_ne_zero hn⟩
  have he : EncodingSize.rationalVector (A i) ≤ rational_matrix_encoding_size A :=
    Finset.single_le_sum (f := fun j ↦ EncodingSize.rationalVector (A j))
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
  exact (vector_size_ge (A i)).trans (he.trans
    ((Nat.le_add_right _ _).trans (size_bounds A b).1))

/-- Uniform in both dimension and row count. This bounds the binary
logarithm of the initial ratio, not the running time of vertex enumeration. -/
theorem uniform_ratio : ∃ p : Polynomial ℕ, ∀ {r d : ℕ}
    (U : Matrix (Fin r) (Fin d) ℚ) (v : Fin r → ℚ) (o : Output) (t : ℕ),
    run (system U v) = some (some o,t) →
    Valid U v o ∧ 3*o.2.2 ≤ p.eval (system U v).length := by
  obtain ⟨p,hp⟩ := InitialCenter.uniform
  refine ⟨3 * p.comp (X+X),?_⟩
  intro r d U v o t hr
  rw [execution] at hr
  split at hr
  · rename_i h
    obtain ⟨hi,hc⟩ := (DomainTest.check_iff U v).mp h
    have he := Option.some.inj (Prod.mk.inj (Option.some.inj hr)).1
    subst o
    simp only [eval_mul,eval_ofNat,eval_comp,eval_add,eval_X]
    exact ⟨valid U v hi hc,Nat.mul_le_mul_left _
      ((hp U v).trans (evalMono _ (Nat.add_le_add (dimension U v hi hc) (size_bounds U v).1)))⟩
  · simp at hr

end FlatnessBits.BallStart
