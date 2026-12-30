/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_BoundedTest
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_5.ch9_sec9_5_exercise_9_10_Selector

/-! Test the hypotheses of the compact full-dimensional case of Theorem 9.7.
After the coordinate bounds, a projection to the zero functional detects
infeasibility. On the remaining systems the row scan detects lower dimension. -/

namespace FlatnessBits.DomainTest
open Projection BranchSearch

variable {m n : ℕ}

/-- Varying one coordinate of an interior point forces the corresponding
coefficient of a constant linear functional to vanish. -/
theorem constant_zero {P : Set (Fin n → ℝ)} (hint : (interior P).Nonempty)
    (d : Fin n → ℤ) {c : ℝ} (hc : ∀ x ∈ P, integral_direction_linear_form d x = c) :
    d = 0 := by
  obtain ⟨x,hx⟩ := hint
  obtain ⟨r,hr,hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx)
  funext j
  let v : Fin n → ℝ := Pi.single j (r/2)
  have hv : x + v ∈ P := by
    apply hball
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, show v = Pi.single j (r/2) from rfl,
      Pi.norm_single, Real.norm_eq_abs, abs_of_pos (half_pos hr)]
    exact half_lt_self hr
  have h := (hc _ hv).trans (hc _ (interior_subset hx)).symm
  unfold integral_direction_linear_form v at h
  rw [dotProduct_add, dotProduct_single, add_eq_left] at h
  have hj := (mul_eq_zero.mp h).resolve_right (half_pos hr).ne'
  simpa using hj

theorem scan_none (A : Matrix (Fin m) (Fin (n + 1)) ℚ) (b : Fin m → ℚ)
    (hint : (interior (rational_matrix_polyhedron A b)).Nonempty)
    (hc : IsCompact (rational_matrix_polyhedron A b)) : scan A b = none := by
  cases he : scan A b with
  | none => rfl
  | some i =>
    obtain ⟨hne,l,hl⟩ := scan_spec A b he
    have h := encloses A b _ hc hl
    exact (hne (constant_zero hint _ (c := (l : ℝ))
      (fun x hx ↦ le_antisymm (h x hx).2 (h x hx).1))).elim

/-- In dimension zero the ambient space has just one point. -/
def noFixed : {n : ℕ} → Matrix (Fin m) (Fin n) ℚ → (Fin m → ℚ) → Bool
  | 0, _, _ => true
  | _ + 1, A, b => (scan A b).isNone

def check (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ) : Bool :=
  BoundedTest.check A b && (extrema A b 0).isSome && noFixed A b

theorem check_iff (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ) :
    check A b = true ↔
      (interior (rational_matrix_polyhedron A b)).Nonempty ∧
        IsCompact (rational_matrix_polyhedron A b) := by
  simp only [check, Bool.and_eq_true]
  constructor
  · rintro ⟨⟨hb,he⟩,hs⟩
    have hc := BoundedTest.sound A b hb
    have hne : (rational_matrix_polyhedron A b).Nonempty := by
      by_contra hem
      rw [(extrema_none A b 0 hc).mpr (Set.not_nonempty_iff_eq_empty.mp hem)] at he
      contradiction
    refine ⟨?_,hc⟩
    cases n with
    | zero =>
      obtain ⟨x,hx⟩ := hne
      have hu : rational_matrix_polyhedron A b = Set.univ := by
        apply Set.eq_univ_of_forall
        intro y
        rwa [Subsingleton.elim y x]
      rw [hu, interior_univ]
      exact Set.univ_nonempty
    | succ n =>
      exact scan_complete A b hc hne (Option.isNone_iff_eq_none.mp hs)
  · rintro ⟨hint,hc⟩
    have hne := hint.mono interior_subset
    obtain ⟨l,u,he⟩ := extrema_nonempty A b 0 hc hne
    refine ⟨⟨BoundedTest.complete A b hne hc, by rw [he]; rfl⟩,?_⟩
    cases n with
    | zero => rfl
    | succ n => simp only [noFixed, scan_none A b hint hc, Option.isNone_none]

end FlatnessBits.DomainTest
