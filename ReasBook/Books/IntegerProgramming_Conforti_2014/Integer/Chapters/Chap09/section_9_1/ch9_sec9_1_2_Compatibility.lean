/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_theorem_9_10

/-- The concrete solver data for the rational-polytope consequence of the flatness theorem. The
certification predicate `RationalPolytopeFlatnessAlgorithm.Certified` records the polynomial-time
bound and the guaranteed output on full-dimensional compact inputs. -/
structure RationalPolytopeFlatnessAlgorithm (m n : ℕ) where
  run
      (A : Matrix (Fin m) (Fin n) ℚ)
      (b : Fin m → ℚ) :
      Option
        (Sum (IntegralPointCertificate (rational_matrix_polyhedron A b))
          (FlatDirectionCertificate (rational_matrix_polyhedron A b)))
  runTime
      (A : Matrix (Fin m) (Fin n) ℚ)
      (b : Fin m → ℚ) :
      ℕ

/-- Evaluate a rational-polytope flatness algorithm via its solver map. -/
instance rationalPolytopeFlatnessAlgorithmCoeFun (m n : ℕ) :
    CoeFun (RationalPolytopeFlatnessAlgorithm m n) (fun _ ↦
      (A : Matrix (Fin m) (Fin n) ℚ) →
      (b : Fin m → ℚ) →
        Option
          (Sum (IntegralPointCertificate (rational_matrix_polyhedron A b))
            (FlatDirectionCertificate (rational_matrix_polyhedron A b)))) where
  coe algorithm := algorithm.run

namespace RationalPolytopeFlatnessAlgorithm

/-- `Certified algorithm` means that `algorithm` satisfies the explicit polynomial-time bound from
Theorem 9.7 (2) and returns the promised Chapter 9 flatness output on every full-dimensional
compact rational polyhedron. -/
structure Certified
    {m n : ℕ} (algorithm : RationalPolytopeFlatnessAlgorithm m n) : Prop where
  polynomial_time :
    ∃ π : Polynomial ℕ,
      ∀ (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ),
        algorithm.runTime A b ≤ π.eval (n + rational_linear_system_encoding_size A b)
  correct
      (A : Matrix (Fin m) (Fin n) ℚ)
      (b : Fin m → ℚ)
      (hfull : (interior (rational_matrix_polyhedron A b)).Nonempty)
      (hcompact : IsCompact (rational_matrix_polyhedron A b)) :
      ∃ out,
        algorithm A b = some out

/-- A rational-polytope flatness algorithm satisfies its explicit polynomial running-time bound. -/
theorem runTime_le
    {m n : ℕ}
    (algorithm : RationalPolytopeFlatnessAlgorithm m n)
    (hcert : Certified algorithm) :
    ∃ π : Polynomial ℕ,
      ∀ (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ),
        algorithm.runTime A b ≤ π.eval (n + rational_linear_system_encoding_size A b) :=
  hcert.polynomial_time

/-- On a full-dimensional compact rational polyhedron, a rational-polytope flatness algorithm
returns an explicit output in the canonical Chapter 9 flatness format. -/
theorem output_spec
    {m n : ℕ}
    (algorithm : RationalPolytopeFlatnessAlgorithm m n)
    (hcert : Certified algorithm)
    (A : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ)
    (hfull : (interior (rational_matrix_polyhedron A b)).Nonempty)
    (hcompact : IsCompact (rational_matrix_polyhedron A b)) :
    ∃ out,
      algorithm A b = some out :=
  hcert.correct A b hfull hcompact

end RationalPolytopeFlatnessAlgorithm

open scoped Matrix

section Theorem910

variable {m n : ℕ}

/-- A fixed-dimension rational-polytope flatness algorithm packages the Chapter 9.7 solver
uniformly over all row counts `m`. The output owner remains the canonical Chapter 9 flatness
output
`Sum (IntegralPointCertificate (rational_matrix_polyhedron A b))
  (FlatDirectionCertificate (rational_matrix_polyhedron A b))`. -/
structure FixedDimensionRationalPolytopeFlatnessAlgorithm (n : ℕ) where
  algorithm (m : ℕ) : RationalPolytopeFlatnessAlgorithm m n

namespace FixedDimensionRationalPolytopeFlatnessAlgorithm

/-- Evaluate a fixed-dimension flatness algorithm on the system `A x ≤ b`. -/
instance fixedDimensionRationalPolytopeFlatnessAlgorithmCoeFun (n : ℕ) :
    CoeFun (FixedDimensionRationalPolytopeFlatnessAlgorithm n) (fun _ ↦
      ∀ {m : ℕ},
        (A : Matrix (Fin m) (Fin n) ℚ) →
        (b : Fin m → ℚ) →
          Option
            (Sum (IntegralPointCertificate (rational_matrix_polyhedron A b))
              (FlatDirectionCertificate (rational_matrix_polyhedron A b)))) where
  coe algorithm := fun {_} A b ↦ algorithm.algorithm _ A b

/-- `Certified algorithm` means that every row-count component of `algorithm` is a certified
Chapter 9.7 flatness solver and that the running-time bound is uniform in the number of
inequalities. -/
structure Certified
    {n : ℕ} (algorithm : FixedDimensionRationalPolytopeFlatnessAlgorithm n) : Prop where
  componentCertified (m : ℕ) :
    RationalPolytopeFlatnessAlgorithm.Certified (algorithm.algorithm m)
  polynomial_time :
    ∃ p : Polynomial ℕ,
      ∀ {m : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ),
        (algorithm.algorithm m).runTime A b ≤ p.eval
          (rational_linear_system_encoding_size A b)

/-- A fixed-dimension flatness algorithm satisfies its explicit polynomial running-time bound,
uniformly in the number of inequalities. -/
theorem runTime_le
    (algorithm : FixedDimensionRationalPolytopeFlatnessAlgorithm n)
    (hcert : Certified algorithm) :
    ∃ p : Polynomial ℕ,
      ∀ {m : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ),
        (algorithm.algorithm m).runTime A b ≤ p.eval
          (rational_linear_system_encoding_size A b) :=
  hcert.polynomial_time

/-- On a full-dimensional compact rational polyhedron `rational_matrix_polyhedron A b`, a
fixed-dimension flatness algorithm returns an explicit Chapter 9 flatness output. -/
theorem output_spec
    (algorithm : FixedDimensionRationalPolytopeFlatnessAlgorithm n)
    (hcert : Certified algorithm)
    (A : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ)
    (hfull : (interior (rational_matrix_polyhedron A b)).Nonempty)
    (hcompact : IsCompact (rational_matrix_polyhedron A b)) :
    ∃ out,
      algorithm A b = some out := by
  have hcomponent :
      RationalPolytopeFlatnessAlgorithm.Certified (algorithm.algorithm m) :=
    hcert.componentCertified m
  simpa using
    RationalPolytopeFlatnessAlgorithm.output_spec (algorithm.algorithm m) hcomponent A b
      hfull hcompact

end FixedDimensionRationalPolytopeFlatnessAlgorithm

end Theorem910

namespace FlatnessBits.LegacyPolytope

variable {m n : ℕ}

/-- Read the first n integer coordinates and keep the unconsumed suffix. -/
def readVector : (n : ℕ) → Bits → Option ((Fin n → ℤ) × Bits)
  | 0, xs => some ((fun i ↦ Fin.elim0 i), xs)
  | k + 1, xs => do
    let (z, ys) ← readInt xs
    let (v, zs) ← readVector k ys
    return (Fin.cons z v, zs)

@[simp] theorem readVector_vector (v : Fin n → ℤ) (xs : Bits) :
    readVector n (vector v ++ xs) = some (v, xs) := by
  induction n with
  | zero =>
    rw [show v = fun i ↦ Fin.elim0 i from Subsingleton.elim _ _]
    simp [readVector, vector]
  | succ k ih =>
    have hv : vector v = integer (v 0) ++ vector (fun i : Fin k ↦ v i.succ) := by
      simp [vector, List.ofFn_succ]
    rw [hv, List.append_assoc]
    simp [readVector, ih]
    funext i
    exact Fin.cases (by simp) (fun j ↦ by simp) i

def decode (n : ℕ) : Bits → Option (Sum (Fin n → ℤ) (Fin n → ℤ))
  | [] => none
  | tag :: xs => do
    let (v, rest) ← readVector n xs
    if rest.isEmpty then return (if tag then .inr v else .inl v)
    else none

abbrev Cert (P : Set (Fin n → ℝ)) :=
  Sum (IntegralPointCertificate P) (FlatDirectionCertificate P)

theorem decode_encode {P : Set (Fin n → ℝ)} (c : Cert P) :
    decode n (encodeCertificate c) = some (c.map (fun z ↦ z.1) (fun d ↦ d.1)) := by
  have hv (v : Fin n → ℤ) : readVector n (vector v) = some (v, []) := by
    simpa using readVector_vector v []
  cases c <;> simp [encodeCertificate, encodeAnswer, decode, hv]

/-- The legacy codomain carries proofs of facts about sets of real vectors.
This logical view may reject an invalid payload. Neither the tag nor the
coordinates are selected by this view. -/
noncomputable def attach (P : Set (Fin n → ℝ)) : Sum (Fin n → ℤ) (Fin n → ℤ) → Option (Cert P) := by
  classical
  exact fun
    | .inl z => if h : Int.cast ∘ z ∈ P then some (.inl ⟨z,h⟩) else none
    | .inr d =>
      if h : d ≠ 0 ∧ directional_width P d ≤ flat_direction_bound n then
        some (.inr ⟨d,h⟩)
      else none

theorem attach_decode {P : Set (Fin n → ℝ)} (c : Cert P) :
    (decode n (encodeCertificate c)).bind (attach P) = some c := by
  rw [decode_encode]
  cases c with
  | inl z => simp [attach, z.2]
  | inr d => simp [attach, d.2.1, d.2.2]

end FlatnessBits.LegacyPolytope

namespace FlatnessBits.LegacyPolytope

variable {m n : ℕ}

/-- Run the two programs once. On a failed computation the bounded interpreter
charges the whole deadline (padding a stuck machine to the timeout).
Successful runs pay exactly their measured number of instructions. -/
def recordRun (s : Pipeline) (x : Bits) (fuel : ℕ) : Option Bits × ℕ :=
  match s.runPair x fuel with
  | some (z, t) => (some z, t)
  | none => (none, fuel)

theorem recordRun_le (s : Pipeline) (x : Bits) (fuel : ℕ) :
    (recordRun s x fuel).2 ≤ fuel := by
  unfold recordRun
  cases h : s.runPair x fuel with
  | none => exact le_rfl
  | some pair =>
    obtain ⟨z, t⟩ := pair
    obtain ⟨_, _, _, _, _, _, _, _, ht⟩ := Pipeline.trace h
    exact ht

/-- The typed legacy projection of the finite bit program. The logical
certificate view is external to the bit machine. -/
noncomputable def component (s : Pipeline) (m n : ℕ) : RationalPolytopeFlatnessAlgorithm m n where
  run A b :=
    let x := system A b
    let r := recordRun s x (s.bound.eval x.length)
    r.1.bind fun z ↦ (decode n z).bind (attach (rational_matrix_polyhedron A b))
  runTime A b :=
    let x := system A b
    (recordRun s x (s.bound.eval x.length)).2

theorem component_bound (s : Pipeline) (n : ℕ) :
    ∃ p : Polynomial ℕ, ∀ {m : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ),
      (component s m n).runTime A b ≤ p.eval (rational_linear_system_encoding_size A b) := by
  refine ⟨s.bound.comp (Polynomial.C 5 * Polynomial.X + Polynomial.C (2 * n.size + 2)), ?_⟩
  intro m A b
  refine (recordRun_le s (system A b) (s.bound.eval (system A b).length)).trans ?_
  rw [Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X, Polynomial.eval_C]
  exact evalMono _ (by have := (size_bounds A b).2; omega)

theorem component_exact {s : Pipeline} (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)
    (c : Cert (rational_matrix_polyhedron A b)) {t : ℕ}
    (h : s.runPair (system A b) (s.bound.eval (system A b).length) =
      some (encodeCertificate c, t)) :
    (component s m n).run A b = some c ∧ (component s m n).runTime A b = t ∧
      (encodeCertificate c).length < t := by
  obtain ⟨_, _, _, _, _, ht, _, hz, _⟩ := Pipeline.trace h
  refine ⟨?_, ?_, by omega⟩
  · simp only [component, recordRun, h]
    exact attach_decode c
  · simp only [component, recordRun, h]

theorem certified {s : Pipeline} (hs : PolytopeCorrect s n) (m : ℕ) :
    RationalPolytopeFlatnessAlgorithm.Certified (component s m n) := by
  obtain ⟨p, hp⟩ := component_bound s n
  constructor
  · exact ⟨p, fun A b ↦ (hp A b).trans (evalMono p (Nat.le_add_left _ _))⟩
  · intro A b hf hc
    obtain ⟨c,t,hr⟩ := hs A b hf hc
    exact ⟨c, (component_exact A b c hr).1⟩

noncomputable def family (s : Pipeline) (n : ℕ) : FixedDimensionRationalPolytopeFlatnessAlgorithm n :=
  ⟨fun m ↦ component s m n⟩

theorem family_certified {s : Pipeline} (hs : PolytopeCorrect s n) :
    FixedDimensionRationalPolytopeFlatnessAlgorithm.Certified (family s n) :=
  ⟨certified hs, component_bound s n⟩

theorem original_97_of_uniform (h : UniformPolytopeFlatness) (m n : ℕ) :
    ∃ algorithm : RationalPolytopeFlatnessAlgorithm m n,
      RationalPolytopeFlatnessAlgorithm.Certified algorithm := by
  obtain ⟨s, hs⟩ := h
  exact ⟨component s m n, certified (hs n) m⟩

theorem original_910_of_fixed (h : FixedDimensionFlatness n) :
    ∃ algorithm : FixedDimensionRationalPolytopeFlatnessAlgorithm n,
      FixedDimensionRationalPolytopeFlatnessAlgorithm.Certified algorithm := by
  obtain ⟨s, hs⟩ := h
  exact ⟨family s n, family_certified hs⟩

theorem original_910_zero :
    ∃ algorithm : FixedDimensionRationalPolytopeFlatnessAlgorithm 0,
      FixedDimensionRationalPolytopeFlatnessAlgorithm.Certified algorithm :=
  original_910_of_fixed flatness_zero

end FlatnessBits.LegacyPolytope
