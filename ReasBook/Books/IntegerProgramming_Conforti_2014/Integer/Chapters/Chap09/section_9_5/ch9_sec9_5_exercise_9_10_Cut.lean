/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_5.ch9_sec9_5_exercise_9_10_Cost

/-! Exercise 9.10. Branch in any integral direction. The same integer
change of coordinates is used at every level. Empty congruence classes are
discarded without invoking a child. -/
open scoped Matrix
namespace FlatnessBits.BranchSearch
variable {n m : ℕ}

structure Cut (n : ℕ) where
  d : Fin (n + 1) → ℤ
  lo : ℚ
  hi : ℚ
  T : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ

namespace Cut

variable (c : Cut n) (A : Matrix (Fin m) (Fin (n + 1)) ℚ) (b : Fin m → ℚ)

def Valid : Prop :=
  c.d ≠ 0 ∧ IsUnit c.T.det ∧ c.d ᵥ* c.T = coefficientGcdNormalFormRow c.d ∧
  Levels.Encloses (rational_matrix_polyhedron A b) c.d c.lo c.hi

def D := c.T.submatrix id Fin.succ
def origin (j : ℤ) := (j / coefficientGcd c.d) • c.T.col 0
def childA := A * c.D.map (Int.castRingHom ℚ)
def childb (j : ℤ) := fun i ↦ b i - (A *ᵥ fun k ↦ (c.origin j k : ℚ)) i
def levels := Levels.levels c.lo c.hi

abbrev Builder (m n : ℕ) := Matrix (Fin m) (Fin n) ℚ → (Fin m → ℚ) → Tree n
variable (build : Builder m n)

def layer (j : ℤ) : Tree (n + 1) :=
  if coefficientGcd c.d ∣ j then
    .lift c.D (c.origin j) (build (c.childA A) (c.childb A b j))
  else .empty

def expand := branches (c.levels.map (c.layer A b build))

theorem param (hc : c.Valid A b) (j : ℤ) (hj : coefficientGcd c.d ∣ j) :
    {x : Fin (n + 1) → ℤ | c.d ⬝ᵥ x = j} =
      Set.range (fun y : Fin n → ℤ ↦ c.origin j + c.D *ᵥ y) := by
  simpa only [origin, D, mulVec_cons_eq_smul_col_add_submatrix] using
    solutionSet_eq_range_insertNth c.d hc.1 c.T hc.2.1 hc.2.2.1 j hj

def Complete : Prop :=
  ∀ j ∈ c.levels, coefficientGcd c.d ∣ j →
    candidates (build (c.childA A) (c.childb A b j)) = points (c.childA A) (c.childb A b j)

theorem layer_exact (hc : c.Valid A b) (h : c.Complete A b build) (j : ℤ) (hj : j ∈ c.levels) :
    candidates (c.layer A b build j) = points A b ∩ {x | c.d ⬝ᵥ x = j} := by
  unfold layer
  split
  · next hd => exact lift_covers A b c.d j c.D (c.origin j) (c.param A b hc j hd) _ (h j hj hd)
  · next hd =>
      rw [candidates]
      exact Eq.symm (Set.eq_empty_of_forall_notMem fun x hx ↦
        hd ((intDot_exists_iff_dvd_coefficientGcd c.d j).mp ⟨x,hx.2⟩))

theorem expand_exact (hc : c.Valid A b) (h : c.Complete A b build) :
    candidates (c.expand A b build) = points A b := by
  apply branches_cover
  · intro t ht
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp ht
    rw [c.layer_exact A b build hc h j hj]
    exact Set.inter_subset_left
  · intro x hx
    have hj := Levels.covers hc.2.2.2 x hx
    refine ⟨_, List.mem_map.mpr ⟨_,hj,rfl⟩, ?_⟩
    rw [c.layer_exact A b build hc h _ hj]
    exact ⟨hx,rfl⟩

end Cut
end FlatnessBits.BranchSearch

namespace FlatnessBits.BranchSearch.Cut
variable {n m : ℕ}
variable (c : Cut n) (A : Matrix (Fin m) (Fin (n + 1)) ℚ) (b : Fin m → ℚ)
  (build : Builder m n)

theorem expand_cost (r : ℕ)
    (h : ∀ j ∈ c.levels, coefficientGcd c.d ∣ j →
      budget (build (c.childA A) (c.childb A b j)) ≤ r) :
    budget (c.expand A b build) ≤ c.levels.length * (r + ops n + 2) + 1 := by
  unfold expand
  have hb : ∀ t ∈ c.levels.map (c.layer A b build), budget t ≤ r + ops n + 1 := by
    intro t ht
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp ht
    unfold layer
    split
    · next hd =>
      rw [budget]
      exact Nat.add_le_add_right (Nat.add_le_add_right (h j hj hd) _) _
    · rw [budget]; omega
  simpa only [List.length_map] using cost_branches _ _ hb

end FlatnessBits.BranchSearch.Cut
