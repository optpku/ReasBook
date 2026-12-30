/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_WordMembership
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_OuterTest

/-! Charge both feasibility and containment checks on every nonsingular
selection. Singular selections are skipped. Solving the rational equations
and checking for singularity are separate from this cost. -/
namespace FlatnessBits.WordOuter
open VertexTest WordMembership
open Columns (Shape)
variable {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)
  (C : Shape n) (a : Fin n → ℚ)

def row (r : Fin n → Fin m) : Option (Bool × ℕ) :=
  if (A.submatrix r id).det = 0 then some (true, 0) else do
    let y := candidate A b r
    let (ok,t) ← poly A b y
    if !ok then return (true, t)
    let (insideBall,u) ← ellipsoid y C a
    return (insideBall,t+u)

def charge (r : Fin n → Fin m) :=
  if (A.submatrix r id).det = 0 then 0 else
    let y := candidate A b r
    polySteps A b y + if feasible A b y then ellipsoidSteps y C a else 0

theorem row_spec (r : Fin n → Fin m) :
    row A b C a r = some (testRow A b C a r,charge A b C a r) := by
  by_cases h : (A.submatrix r id).det = 0
  · simp [row,charge,testRow,h]
  cases hf : feasible A b (candidate A b r) <;>
    simp [row,charge,testRow,h,poly_spec,hf,ellipsoid_spec]

def scan : List (Fin n → Fin m) → Option (Bool × ℕ)
  | [] => some (true, 0)
  | r :: rs => do
    let (ok,t) ← row A b C a r
    let (v,u) ← scan rs
    return (ok && v,t+u)

theorem scan_spec (rs : List (Fin n → Fin m)) :
    scan A b C a rs = some (rs.all (testRow A b C a), (rs.map (charge A b C a)).sum) := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp [scan,row_spec,ih]

def test := scan A b C a (tuples m n)
def subtotal := ((tuples m n).map (charge A b C a)).sum

theorem test_spec :
    test A b C a = some (VertexTest.check A b C a, subtotal A b C a) :=
  scan_spec A b C a _

def rowLimit (s : ℕ) := s * FractionCost.limit (9*s+8) + ballLimit s

theorem charge_bound (s : ℕ) (r : Fin n → Fin m)
    (h : IsUnit (A.submatrix r id).det →
      size A b (candidate A b r) ≤ s ∧ size C a (candidate A b r) ≤ s) :
    charge A b C a r ≤ rowLimit s := by
  unfold charge rowLimit
  split
  · exact Nat.zero_le _
  · rename_i hn
    obtain ⟨h₁,h₂⟩ := h (isUnit_iff_ne_zero.mpr hn)
    apply Nat.add_le_add
    · apply (poly_bound _ _ _).trans
      exact Nat.mul_le_mul h₁ (FractionCost.mono (by omega))
    · split
      · apply (ellipsoid_bound _ _ _).trans
        apply FractionCost.mono
        gcongr
      · exact Nat.zero_le _

theorem subtotal_bound (s : ℕ) (h : ∀ r, IsUnit (A.submatrix r id).det →
      size A b (candidate A b r) ≤ s ∧ size C a (candidate A b r) ≤ s) :
    subtotal A b C a ≤ m^n * rowLimit s := by
  have aux (rs : List (Fin n → Fin m)) :
      (rs.map (charge A b C a)).sum ≤ rs.length * rowLimit s := by
    induction rs with
    | nil => simp
    | cons r rs ih =>
      rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,Nat.add_comm (_ * _)]
      exact Nat.add_le_add (charge_bound A b C a s r (h r)) ih
  simpa only [tuples_length] using aux (tuples m n)

end FlatnessBits.WordOuter
