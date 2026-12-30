/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_RationalOrder
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_ExactRounding

/-! Final rational comparisons for the two inclusions. Build the rows
using rational arithmetic. Run every comparison, including those after a
false verdict. Only binary arithmetic and sign subcalls are metered. -/
open scoped Matrix
namespace FlatnessBits.InclusionCost
open RationalOrder Columns FlatnessGeometry

abbrev Row := ℚ × ℚ

def run : List Row → Option (Bool × ℕ)
  | [] => some (true, 0)
  | (x,y) :: rs => do
    let (v,t) ← RationalOrder.le x y
    let (b,u) ← run rs
    return (v.headD false && b, t+u)

def charge (xs : List Row) := (xs.map fun p ↦ cost (width p.1 p.2)).sum

theorem execution (xs : List Row) : run xs =
    some (xs.all (fun p ↦ decide (p.1 ≤ p.2)), charge xs) := by
  induction xs with
  | nil => rfl
  | cons p xs ih =>
    rcases p with ⟨x,y⟩
    simp [run, RationalOrder.execution, ih, charge]

variable {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)
  (C : Shape n) (a : Fin n → ℚ)

def inner : List Row :=
  let F := A * Checked.shapeInverse (innerMatrix C)
  let s := b - A *ᵥ a
  (List.finRange m).flatMap fun i ↦ [(0,s i), (F i ⬝ᵥ F i, (s i)^2)]

def outer : List Row :=
  let active := (VertexTest.tuples m n).filter fun r ↦
    decide ((A.submatrix r id).det ≠ 0) && VertexTest.feasible A b (VertexTest.candidate A b r)
  active.map fun r ↦
    let y := VertexTest.candidate A b r
    (∑ i, ((C *ᵥ (y - a)) i)^2, 1)

theorem inner_spec (hc : IsUnit C.det) :
    (inner A b C a).all (fun p ↦ decide (p.1 ≤ p.2)) = true ↔
      InnerTest.check A b (innerMatrix C) a = true := by
  have hd := isUnit_iff_ne_zero.mp (innerMatrix_nonsingular hc)
  simp [inner, List.all_eq_true, InnerTest.check, hd]

theorem outer_spec :
    (outer A b C a).all (fun p ↦ decide (p.1 ≤ p.2)) = true ↔
      VertexTest.check A b C a = true := by
  rw [VertexTest.check_iff_rows]
  rw [outer]
  simp only [List.all_map, List.all_eq_true, List.mem_filter, VertexTest.tuples_mem,
    true_and, Bool.and_eq_true, Function.comp_apply, decide_eq_true_eq, and_imp,
    isUnit_iff_ne_zero, ← VertexTest.feasible_iff, ← VertexTest.inside_iff, VertexTest.inside]

def rows := inner A b C a ++ outer A b C a

theorem count : (rows A b C a).length ≤ m*2 + m^n := by
  have hi : (inner A b C a).length = m*2 := by
    simp [inner, List.length_flatMap]
  rw [rows, List.length_append, hi]
  apply Nat.add_le_add_left
  unfold outer
  simp only [List.length_map]
  exact (List.length_filter_le _ _).trans_eq (VertexTest.tuples_length m n)

def verify : Option (Bool × ℕ) :=
  if C.det ≠ 0 ∧ BoundedTest.check A b = true then run (rows A b C a)
  else some (false, 0)

theorem verify_spec : verify A b C a =
    some (ExactRounding.check A b C a,
      if C.det ≠ 0 ∧ BoundedTest.check A b = true then charge (rows A b C a) else 0) := by
  by_cases hc : C.det ≠ 0
  · cases hb : BoundedTest.check A b with
    | false => simp [verify,hb,ExactRounding.check]
    | true =>
      have hi := inner_spec A b C a (isUnit_iff_ne_zero.mpr hc)
      have ho := outer_spec A b C a
      have hp : C.det ≠ 0 ∧ BoundedTest.check A b = true := ⟨hc,hb⟩
      rw [verify, if_pos hp, if_pos (And.intro hc (rfl : true = true)), execution]
      simp only [Option.some.injEq,Prod.mk.injEq,and_true]
      apply Bool.eq_iff_iff.mpr
      simp [rows,hi,ho,ExactRounding.check,hc,hb]
  · simp [verify,hc,ExactRounding.check]

/-- The maximum comparison width is taken over the rational values actually
present in the list, including repeated vertices. -/
def maxWidth : List Row → ℕ
  | [] => 0
  | p :: ps => max (width p.1 p.2) (maxWidth ps)

theorem charge_bound (xs : List Row) :
    charge xs ≤ xs.length * cost (maxWidth xs) := by
  have mono : Monotone cost := by
    intro x y h
    unfold cost
    gcongr
  induction xs with
  | nil => simp [charge]
  | cons p ps ih =>
    have eq : charge (p :: ps) = cost (width p.1 p.2) + charge ps := by simp [charge]
    rw [eq, List.length_cons, maxWidth, Nat.succ_mul, Nat.add_comm (ps.length * _)]
    exact Nat.add_le_add (mono (le_max_left _ _))
      (ih.trans (Nat.mul_le_mul_left _ (mono (le_max_right _ _))))

theorem verify_bound {ok : Bool} {t : ℕ} (h : verify A b C a = some (ok, t)) :
    t ≤ (m*2 + m^n) * cost (maxWidth (rows A b C a)) := by
  rw [verify_spec] at h
  have e := (Prod.mk.inj (Option.some.inj h)).2
  rw [← e]
  split
  · exact (charge_bound _).trans (Nat.mul_le_mul_right _ (count A b C a))
  · exact Nat.zero_le _

end FlatnessBits.InclusionCost
