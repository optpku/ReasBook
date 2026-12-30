/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap07.section_7_5.ch7_sec7_5_theorem_7_22.Exact.Boundary

/-! Exact recursion for Theorem 7.22. A Step carries its local certificate.
Every choice of violated row and every minimum work. Count center tests,
including the last successful or degenerate test. -/
noncomputable section
namespace Exact722
open EllipsoidCut MeasureTheory Matrix
open scoped Matrix
variable {n m : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)

def row (i : Fin m) : V n := (A.map (Rat.castHom ℝ)) i

inductive Step (E : Body n) where
  | found (h : E.center ∈ rational_matrix_polyhedron A b)
  | flat (i : Fin m) (violated : (b i : ℝ) < row A i ⬝ᵥ E.center)
      (empty : interior (cut E (row A i) (b i)) = ∅)
  | next (i : Fin m) (violated : (b i : ℝ) < row A i ⬝ᵥ E.center)
      (full : (interior (cut E (row A i) (b i))).Nonempty)
      (F : Body n) (best : Minimum (cut E (row A i) (b i)) F)

open Classical in
def chooseStep (E : Body n) : Step A b E :=
  if h : ∃ i, (b i : ℝ) < row A i ⬝ᵥ E.center then
    let i := h.choose
    let a := row A i
    have hv : (b i : ℝ) < a ⬝ᵥ E.center := h.choose_spec
    if test : gap E a (b i) ^ 2 < normal E a ⬝ᵥ normal E a then
      have g := (full_iff hv).mpr test
      let opt := exists_minimum E (fun _ hx => hx.1) g
      .next i h.choose_spec g opt.choose opt.choose_spec
    else .flat i hv (Set.not_nonempty_iff_eq_empty.mp (mt (full_iff hv).mp test))
  else .found ((mem_rational_matrix_polyhedron A b _).mpr fun i =>
    le_of_not_gt fun hi => h ⟨i,hi⟩)

def Body.state (E : Body n) : RealEllipsoid n := ⟨E.center,E.carrier⟩

variable {A b}
def Step.state {E : Body n} : Step A b E → EllipsoidAlgorithmStep m n
  | .found _ => .feasiblePoint E.center
  | .flat .. => .emptyInterior
  | .next i _ _ F _ => .next i F.state

theorem Step.valid {E : Body n} (s : Step A b E) : s.state.IsValidAt A b E.state := by
  cases s with
  | found h => exact ⟨rfl,h⟩
  | flat i h g => exact ⟨i,h,g⟩
  | next i h _ F best => exact ⟨h,best.1⟩

abbrev Policy (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ) := ∀ E, Step A b E

def run (p : Policy A b) : ℕ → Body n → EllipsoidFeasibilityOutput n × ℕ
  | 0, _ => (.emptyInterior,0)
  | k+1, E =>
    match p E with
    | .found _ => (.feasiblePoint E.center,1)
    | .flat .. => (.emptyInterior,1)
    | .next _ _ _ F _ =>
      let r := run p k F
      (r.1,r.2+1)

theorem correct (p : Policy A b) (k : ℕ) (E : Body n) {S : Set (V n)}
    (sub : S ⊆ rational_matrix_polyhedron A b) (he : S ⊆ E.carrier)
    (safe : (interior (rational_matrix_polyhedron A b)).Nonempty →
      (interior S).Nonempty ∧ ENNReal.ofReal (ratio n)^k * volume E.carrier < volume S) :
    (run p k E).1.IsCorrect A b ∧ (run p k E).2 ≤ k := by
  induction k generalizing E with
  | zero =>
    refine ⟨Set.not_nonempty_iff_eq_empty.mp fun hi => ?_, le_rfl⟩
    have g := (safe hi).2
    rw [pow_zero, one_mul] at g
    exact (not_lt_of_ge (measure_mono he)) g
  | succ k ih =>
    have keep (i : Fin m) : S ⊆ cut E (row A i) (b i) :=
      fun x hx => ⟨he hx,(mem_rational_matrix_polyhedron A b x).mp (sub hx) i⟩
    rw [run]
    cases p E with
    | found h => exact ⟨h,Nat.succ_le_succ (Nat.zero_le _)⟩
    | flat i _ hempty =>
      refine ⟨Set.not_nonempty_iff_eq_empty.mp fun hi => ?_, Nat.succ_le_succ (Nat.zero_le _)⟩
      exact ((safe hi).1.mono (interior_mono (keep i))).ne_empty hempty
    | next i hv full F best =>
      have hc := contraction hv (full.mono interior_subset) best
      have g := ih F ((keep i).trans best.1) (fun hi => by
        refine ⟨(safe hi).1,lt_of_le_of_lt (mul_le_mul_right hc _) ?_⟩
        rw [← mul_assoc,← pow_succ]
        exact (safe hi).2)
      exact ⟨g.1,Nat.succ_le_succ g.2⟩

theorem from_ball (p : Policy A b) {S : Set (V n)} {B r k : ℕ}
    (sub : S ⊆ rational_matrix_polyhedron A b) (he : S ⊆ ball 0 (2^B))
    (safe : (interior (rational_matrix_polyhedron A b)).Nonempty →
      (interior S).Nonempty ∧ ∃ z, ball z ((2^r)⁻¹) ⊆ S)
    (hk : budget n B r ≤ k) :
    (run p k (start n B)).1.IsCorrect A b ∧ (run p k (start n B)).2 ≤ k := by
  refine correct p k _ sub (by rwa [start_eq]) fun hi => ?_
  obtain ⟨hs,z,hz⟩ := safe hi
  have hr : ENNReal.ofReal (ratio n) ≤ 1 := ENNReal.ofReal_le_one.mpr
    (inv_le_one_of_one_le₀ (by linarith [(step_bounds n).1] : 1 ≤ 1+stepSize n/2))
  refine ⟨hs,lt_of_le_of_lt (mul_le_mul_left (pow_le_pow_of_le_one (by positivity) hr hk) _) ?_⟩
  exact (strict_gap n B r).trans_le ((inner_volume z r).trans (measure_mono hz))

end Exact722
