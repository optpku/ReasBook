/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_Compatibility
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_5.ch9_sec9_5_exercise_9_10_Leaf
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_remark_9_9.Algorithm

/-! Original interfaces, followed by conditional refinements from measured bit programs.
The affine-image convention of the old interface is explicit. No free matrix inversion. -/

section Exercise910

variable {m n : ℕ}

/-- A witness-producing algorithm for fixed-dimension integral feasibility returns an explicit
integral-point certificate for the rational polyhedron `rational_matrix_polyhedron A b` whenever
that polyhedron contains an integral point, and it runs in time polynomial in the encoding size of
the input system. -/
structure IntegralFeasibilityAlgorithm (n : ℕ) where
  run {m : ℕ}
      (A : Matrix (Fin m) (Fin n) ℚ)
      (b : Fin m → ℚ) :
      Option (IntegralPointCertificate (rational_matrix_polyhedron A b))
  runTime {m : ℕ}
      (A : Matrix (Fin m) (Fin n) ℚ)
      (b : Fin m → ℚ) :
      ℕ
  complete {m : ℕ}
      (A : Matrix (Fin m) (Fin n) ℚ)
      (b : Fin m → ℚ)
      (hP : _root_.contains_integral_point (rational_matrix_polyhedron A b)) :
      ∃ point : IntegralPointCertificate (rational_matrix_polyhedron A b),
        run A b = some point
  polynomial_time :
    ∃ p : Polynomial ℕ,
      ∀ {m : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ),
        runTime A b ≤ p.eval (rational_linear_system_encoding_size A b)

namespace IntegralFeasibilityAlgorithm

/-- A witness-producing integral-feasibility algorithm satisfies its explicit polynomial
running-time bound, uniformly in the number of inequalities. -/
theorem runTime_le
    (algorithm : IntegralFeasibilityAlgorithm n) :
    ∃ p : Polynomial ℕ,
      ∀ {m : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ),
        algorithm.runTime A b ≤ p.eval (rational_linear_system_encoding_size A b) :=
  algorithm.polynomial_time

/-- If the input rational polyhedron contains an integral point, then a witness-producing
integral-feasibility algorithm returns an explicit integral-point certificate. -/
theorem output_spec
    (algorithm : IntegralFeasibilityAlgorithm n)
    (A : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ)
    (hP : _root_.contains_integral_point (rational_matrix_polyhedron A b)) :
    ∃ point : IntegralPointCertificate (rational_matrix_polyhedron A b),
      algorithm.run A b = some point :=
  algorithm.complete A b hP

/-- An explicit integral-point certificate witnesses that the input rational polyhedron contains
an integral point. -/
theorem certificate_spec
    (A : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ)
    (point : IntegralPointCertificate (rational_matrix_polyhedron A b)) :
    _root_.contains_integral_point (rational_matrix_polyhedron A b) := by
  exact point.contains_integral_point

end IntegralFeasibilityAlgorithm
end Exercise910

noncomputable section Remark99
/-- A polynomial-time algorithm for the ellipsoid flatness problem returns, on each nonsingular
rational ellipsoid input `(a, C)`, one of the two outputs described by
`Sum (IntegralPointCertificate (rational_ellipsoid C a))
  (EllipsoidFlatDirectionCertificate (rational_ellipsoid C a))`, together with a polynomial upper
bound on its running time in the encoding size of `(a, C)`. -/
structure RationalEllipsoidFlatnessAlgorithm (n : ℕ) where
  run :
    (a : Fin n → ℚ) →
    (C : Matrix (Fin n) (Fin n) ℚ) →
      Option
        (Sum (IntegralPointCertificate (rational_ellipsoid C a))
          (EllipsoidFlatDirectionCertificate (rational_ellipsoid C a)))
  runningTime :
    (a : Fin n → ℚ) →
    (C : Matrix (Fin n) (Fin n) ℚ) →
      ℕ
  polynomial_time :
    ∃ p : Polynomial ℕ,
      ∀ a : Fin n → ℚ, ∀ C : Matrix (Fin n) (Fin n) ℚ,
        runningTime a C ≤ p.eval (rational_ellipsoid_encoding_size a C)
  correct :
    ∀ a : Fin n → ℚ, ∀ C : Matrix (Fin n) (Fin n) ℚ,
      IsUnit C.det →
        ∃ out :
          Sum (IntegralPointCertificate (rational_ellipsoid C a))
            (EllipsoidFlatDirectionCertificate (rational_ellipsoid C a)),
          run a C = some out

/-- Evaluate a rational-ellipsoid flatness algorithm via its solver map. -/
instance rationalEllipsoidFlatnessAlgorithmCoeFun (n : ℕ) :
    CoeFun (RationalEllipsoidFlatnessAlgorithm n) (fun _ ↦
      (a : Fin n → ℚ) →
      (C : Matrix (Fin n) (Fin n) ℚ) →
        Option
          (Sum (IntegralPointCertificate (rational_ellipsoid C a))
            (EllipsoidFlatDirectionCertificate (rational_ellipsoid C a)))) where
  coe algorithm := algorithm.run

namespace RationalEllipsoidFlatnessAlgorithm

/-- A rational-ellipsoid flatness algorithm satisfies its explicit polynomial running-time bound.
-/
theorem runningTime_le
    {n : ℕ}
    (algorithm : RationalEllipsoidFlatnessAlgorithm n) :
    ∃ p : Polynomial ℕ,
      ∀ a : Fin n → ℚ, ∀ C : Matrix (Fin n) (Fin n) ℚ,
        algorithm.runningTime a C ≤ p.eval (rational_ellipsoid_encoding_size a C) :=
  algorithm.polynomial_time

/-- On a nonsingular rational ellipsoid input `(a, C)`, a rational-ellipsoid flatness algorithm
returns an explicit output in the canonical two-branch Chapter 9 flatness format. -/
theorem output_spec
    {n : ℕ}
    (algorithm : RationalEllipsoidFlatnessAlgorithm n)
    (a : Fin n → ℚ)
    (C : Matrix (Fin n) (Fin n) ℚ)
    (hC : IsUnit C.det) :
    ∃ out :
      Sum (IntegralPointCertificate (rational_ellipsoid C a))
        (EllipsoidFlatDirectionCertificate (rational_ellipsoid C a)),
      algorithm a C = some out :=
  algorithm.correct a C hC

end RationalEllipsoidFlatnessAlgorithm

end Remark99

namespace FlatnessBits.WitnessDecode

open FlatnessBits.LegacyPolytope

variable {m n : ℕ}

def readPoint (n : ℕ) : Bits → Option (Fin n → ℤ)
  | false :: xs => match readVector n xs with
    | some (z, []) => some z
    | _ => none
  | _ => none

@[simp] theorem readPoint_ok (z : Fin n → ℤ) : readPoint n (false :: vector z) = some z := by
  have h := readVector_vector z []
  rw [List.append_nil] at h
  simp [readPoint, h]

def raw (s : Solver) (x : Bits) := run s.code x (s.bound.eval x.length)

/-- The cost on timeout is charged at the deadline. On all supported inputs
the success branch records the actual machine count. -/
def charge (s : Solver) (x : Bits) : ℕ :=
  match raw s x with
  | some (_,c) => c
  | none => s.bound.eval x.length

theorem measured_charge {s : Solver} {x y : Bits} (h : s.Produces x y) :
    raw s x = some (y,charge s x) ∧ y.length < charge s x := by
  obtain ⟨c,hc,hlen,_⟩ := Solver.measured h
  change raw s x = some (y,c) at hc
  simp [charge,hc,hlen]

theorem charge_le (s : Solver) (x : Bits) : charge s x ≤ s.bound.eval x.length := by
  unfold charge
  cases h : raw s x with
  | none => exact le_rfl
  | some pair =>
    obtain ⟨y,c⟩ := pair
    unfold raw run at h
    exact (cost_bounds h).2.1

theorem polynomial_charge (s : Solver) (n : ℕ) :
    ∃ p : Polynomial ℕ, ∀ {m : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ),
    charge s (system A b) ≤ p.eval (rational_linear_system_encoding_size A b) := by
  refine ⟨s.bound.comp (Polynomial.C 5 * Polynomial.X + Polynomial.C (2 * n.size + 2)), ?_⟩
  intro m A b
  rw [Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X, Polynomial.eval_C]
  exact (charge_le _ _).trans (evalMono _ (by have := (size_bounds A b).2; omega))

def candidate (s : Solver) (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ) :=
  (raw s (system A b)).bind fun pair ↦ readPoint n pair.1

theorem candidate_sound {s : Solver} (h : FeasibilityCorrect s n)
    (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ) {z : Fin n → ℤ}
    (hz : candidate s A b = some z) : Int.cast ∘ z ∈ rational_matrix_polyhedron A b := by
  rcases h A b with ⟨w,hw⟩ | ⟨_, hu⟩
  · have e := (measured_charge hw).1
    simp only [candidate,e,Option.bind_some,readPoint_ok,Option.some.injEq] at hz
    exact hz ▸ w.2
  · have e := (measured_charge hu).1
    simp [candidate,e,readPoint] at hz

def point {s : Solver} (h : FeasibilityCorrect s n)
    (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ) :
    Option (IntegralPointCertificate (rational_matrix_polyhedron A b)) :=
  (candidate s A b).pmap (fun z hz ↦ ⟨z, candidate_sound h A b hz⟩) (fun _ hz ↦ hz)

theorem decoded {s : Solver} (h : FeasibilityCorrect s n)
    (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ) :
    (point h A b).map (fun w ↦ w.1) = candidate s A b := by
  unfold point
  rw [Option.map_pmap]
  exact (Option.pmap_eq_map _ id _ _).trans (congrFun Option.map_id _)

def feasibility {s : Solver} (h : FeasibilityCorrect s n) : IntegralFeasibilityAlgorithm n where
  run := point h
  runTime A b := charge s (system A b)
  polynomial_time := polynomial_charge s n
  complete A b hf := by
    obtain ⟨z,⟨_,hz⟩,_⟩ := witness_of_feasible h A b hf
    have hc : candidate s A b = some z := by simp [candidate, (measured_charge hz).1]
    rw [← decoded h] at hc
    cases he : point h A b with
    | none => simp [he] at hc
    | some w => exact ⟨w,rfl⟩

theorem feasibility_of_search (h : LenstraSearch n) :
    Nonempty (IntegralFeasibilityAlgorithm n) := by
  obtain ⟨_,hs⟩ := h
  exact ⟨feasibility hs⟩

theorem zero_search_original : Nonempty (IntegralFeasibilityAlgorithm 0) :=
  feasibility_of_search Leaf.search_zero

end FlatnessBits.WitnessDecode

namespace FlatnessBits.WitnessDecode

open FlatnessBits.LegacyPolytope

variable {n : ℕ}

abbrev Sharp (P : Set (Fin n → ℝ)) :=
  Sum (IntegralPointCertificate P) (EllipsoidFlatDirectionCertificate P)

/-- The old interface supplies an affine-image matrix. Charging for an implicit
inversion of that matrix would require a separate computational proof. -/
def ImageCorrect (s : Solver) (n : ℕ) : Prop :=
  ∀ (C : Matrix (Fin n) (Fin n) ℚ) (a : Fin n → ℚ), IsUnit C.det →
    ∃ c : Sharp (rational_ellipsoid C a), s.Produces (system C a) (encodeSharp c)

/-- A logical projection into the original proof-carrying type. The machine
alone computes both the answer tag and every integer coordinate. -/
noncomputable def sharpView (P : Set (Fin n → ℝ)) :
    Sum (Fin n → ℤ) (Fin n → ℤ) → Option (Sharp P) := by
  classical
  exact fun
    | .inl z => if h : Int.cast ∘ z ∈ P then some (.inl ⟨z,h⟩) else none
    | .inr d =>
      if h : (d ≠ 0 ∧ directional_width P d ≤ flat_direction_bound n) ∧
          directional_width P d ≤ ellipsoid_flatness_bound n then
        some (.inr ⟨⟨d,h.1⟩,h.2⟩)
      else none

theorem sharpView_decode {P : Set (Fin n → ℝ)} (c : Sharp P) :
    (decode n (encodeSharp c)).bind (sharpView P) = some c := by
  have hv (v : Fin n → ℤ) : readVector n (vector v) = some (v, []) := by
    simpa using readVector_vector v []
  cases c with
  | inl z => simp [encodeSharp,encodeAnswer,decode,hv,sharpView,z.2]
  | inr d => simp [encodeSharp,encodeAnswer,decode,hv,sharpView,d.1.2.1,d.1.2.2,d.2]

noncomputable def imageRun (s : Solver) (a : Fin n → ℚ) (C : Matrix (Fin n) (Fin n) ℚ) :=
  (raw s (system C a)).bind fun pair ↦
    (decode n pair.1).bind (sharpView (rational_ellipsoid C a))

theorem image_exact {s : Solver} (h : ImageCorrect s n)
    (C : Matrix (Fin n) (Fin n) ℚ) (a : Fin n → ℚ) (u : IsUnit C.det) :
    ∃ c : Sharp (rational_ellipsoid C a), imageRun s a C = some c ∧
      raw s (system C a) = some (encodeSharp c,charge s (system C a)) ∧
      (encodeSharp c).length < charge s (system C a) := by
  obtain ⟨c,hc⟩ := h C a u
  have e := measured_charge hc
  exact ⟨c,by simp only [imageRun,e.1,Option.bind_some,sharpView_decode],e⟩

noncomputable def imageAlgorithm {s : Solver} (h : ImageCorrect s n) :
    RationalEllipsoidFlatnessAlgorithm n where
  run := imageRun s
  runningTime a C := charge s (system C a)
  polynomial_time := by
    obtain ⟨p,hp⟩ := polynomial_charge s n
    refine ⟨p,fun a C ↦ ?_⟩
    rw [rational_ellipsoid_encoding_size, Nat.add_comm]
    exact hp C a
  correct a C hC := by
    obtain ⟨c,hc,_⟩ := image_exact h C a hC
    exact ⟨c,hc⟩

theorem original_99_of_image (h : ∃ s, ImageCorrect s n) :
    Nonempty (RationalEllipsoidFlatnessAlgorithm n) := by
  obtain ⟨_,hs⟩ := h
  exact ⟨imageAlgorithm hs⟩

theorem image_zero : ImageCorrect originSolver 0 := by
  intro C a u
  obtain ⟨c,h⟩ := ellipsoid_zero C a u
  rw [FlatnessGeometry.image_eq_E_inv u, show C⁻¹ = C from Subsingleton.elim _ _]
  exact ⟨c,h⟩

theorem original_99_zero : Nonempty (RationalEllipsoidFlatnessAlgorithm 0) :=
  ⟨imageAlgorithm image_zero⟩

end FlatnessBits.WitnessDecode
