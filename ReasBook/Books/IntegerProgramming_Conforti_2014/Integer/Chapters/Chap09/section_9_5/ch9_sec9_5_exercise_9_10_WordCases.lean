/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_WordDomain

/-! Preprocessing an arbitrary rational system. In particular a projection
onto the zero functional decides real emptiness even when the input may
be unbounded. For a compact proper affine hull, keep the selected row. -/
namespace FlatnessBits.WordCases
open Polynomial
variable {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)

theorem zero_empty :
    Projection.extrema A b 0 = none ↔ rational_matrix_polyhedron A b = ∅ := by
  let s := Projection.project A b 0
  have hv : Projection.values s =
      integral_direction_linear_form 0 '' rational_matrix_polyhedron A b :=
    Projection.project_spec A b 0
  have hc : IsCompact (Projection.values s) := by
    rw [hv]
    apply Set.Finite.isCompact
    refine (Set.finite_singleton (0 : ℝ)).subset ?_
    rintro _ ⟨x,_,rfl⟩
    simp [integral_direction_linear_form,dotProduct]
  change Endpoints.bounds s.A s.b = none ↔ _
  rw [Endpoints.none_iff _ _ (Endpoints.compact_of_image s.set hc)]
  have h : Projection.values s = ∅ ↔ s.set = ∅ := Set.image_eq_empty
  rw [← show Projection.values s = ∅ ↔ rational_matrix_polyhedron s.A s.b = ∅ from h,hv,
    Set.image_eq_empty]

inductive Case (m : ℕ)
  | empty
  | unbounded
  | full
  | fixed (i : Fin m)
  deriving Repr, DecidableEq

def agrees : Case m → Prop
  | .empty => rational_matrix_polyhedron A b = ∅
  | .unbounded => (rational_matrix_polyhedron A b).Nonempty ∧
      ¬ IsCompact (rational_matrix_polyhedron A b)
  | .full => (interior (rational_matrix_polyhedron A b)).Nonempty ∧
      IsCompact (rational_matrix_polyhedron A b)
  | .fixed i =>
    let d := common_denominator_scaled_vector (A i)
    (rational_matrix_polyhedron A b).Nonempty ∧ IsCompact (rational_matrix_polyhedron A b) ∧
      interior (rational_matrix_polyhedron A b) = ∅ ∧ d ≠ 0 ∧
      ∃ l : ℚ, ∀ x ∈ rational_matrix_polyhedron A b, integral_direction_linear_form d x = (l : ℝ)

def run : Option (Case m × ℕ) := do
  let (range,t) ← WordExtrema.run A b 0
  if range.isNone then return (.empty,t)
  let (bounded,u) ← WordBounded.check A b
  if !bounded then return (.unbounded,t+u)
  if n = 0 then return (.full,t+u)
  let (idx,v) ← WordRows.scan A b
  return (idx.elim .full Case.fixed,t+u+v)

def total := WordExtrema.cost A b 0 + WordBounded.cost A b + WordRows.cost A b

theorem execution :
    ∃ z t, run A b = some (z,t) ∧ agrees A b z ∧ t ≤ total A b := by
  cases he : Projection.extrema A b 0 with
  | none =>
    exact ⟨.empty,_,by simp [run,WordExtrema.execution,he],(zero_empty A b).mp he,
      (Nat.le_add_right _ _).trans (Nat.le_add_right _ _)⟩
  | some r =>
    have hne := Set.nonempty_iff_ne_empty.mpr
      (mt (zero_empty A b).mpr (by rw [he]; simp))
    cases hb : BoundedTest.check A b with
    | false =>
      have hc : ¬ IsCompact (rational_matrix_polyhedron A b) := by
        intro h
        have := BoundedTest.complete A b hne h
        simp [hb] at this
      refine ⟨.unbounded,WordExtrema.cost A b 0 + WordBounded.cost A b,?_,⟨hne,hc⟩,
        Nat.le_add_right _ _⟩
      simp [run,WordExtrema.execution,he,WordBounded.execution,hb]
    | true =>
      have hc := BoundedTest.sound A b hb
      cases n with
      | zero =>
        rw [Subsingleton.elim (0 : Fin 0 → ℤ) ![]] at he
        refine ⟨.full,WordExtrema.cost A b 0 + WordBounded.cost A b,?_,
          (DomainTest.check_iff A b).mp ?_,Nat.le_add_right _ _⟩
        · simp [run,WordExtrema.execution,he,WordBounded.execution,hb]
        · simp [DomainTest.check,hb,he,DomainTest.noFixed]
      | succ n =>
        have hr := WordRows.scan_spec A b hc hne
        cases hi : BranchSearch.scan A b with
        | none =>
          refine ⟨.full,total A b,?_,⟨BranchSearch.scan_complete A b hc hne hi,hc⟩,le_rfl⟩
          simp [run,total,WordExtrema.execution,he,WordBounded.execution,hb,hr,hi]
        | some i =>
          obtain ⟨hd,l,hl⟩ := BranchSearch.scan_spec A b hi
          have hx := Projection.encloses A b _ hc hl
          refine ⟨.fixed i,total A b,?_,⟨hne,hc,?_,hd,l,
            fun x h ↦ le_antisymm (hx x h).2 (hx x h).1⟩,le_rfl⟩
          · simp [run,total,WordExtrema.execution,he,WordBounded.execution,hb,hr,hi]
          · apply Set.not_nonempty_iff_eq_empty.mp
            intro hint
            have := DomainTest.scan_none A b hint hc
            simp [hi] at this

theorem certified (d : ℕ) : ∃ p : Polynomial ℕ, ∀ {r : ℕ}
    (U : Matrix (Fin r) (Fin d) ℚ) (v : Fin r → ℚ),
    ∃ z t, run U v = some (z,t) ∧ agrees U v z ∧ t ≤ p.eval (system U v).length := by
  obtain ⟨w,hw⟩ := WordRows.polynomial d
  refine ⟨(ProjectionPolynomial.poly d).comp (X + C (EncodingSize.integerVector (0 : Fin d → ℤ))) +
    WordBounded.envelope d + w,?_⟩
  intro r U v
  obtain ⟨z,t,h,hz,ht⟩ := execution U v
  refine ⟨z,t,h,hz,ht.trans (le_trans ?_ (evalMono _ (size_bounds U v).1))⟩
  simp only [eval_add,eval_comp,eval_C,eval_X]
  exact Nat.add_le_add (Nat.add_le_add (WordExtrema.bound U v 0) (WordBounded.bound U v)) (hw U v)

end FlatnessBits.WordCases
