/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_5.ch9_sec9_5_exercise_9_10_Projection
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_FractionCost

/-! Fourier–Motzkin row selection. Each final coefficient is read by two
signed expression tests. The cost counts their word instructions, excluding
list construction, Cartesian products, and control between subprograms. -/
namespace FlatnessBits.ProjectionSigns
open FractionExpr FractionEval FractionOps

variable {m n : ℕ}

def classify (q : ℚ) : Option (Bool × Bool × Bool × ℕ) := do
  let (p,t) ← test (.lit q)
  let (r,u) ← test (.sub (.lit 0) (.lit q))
  return (!r, !p, p && r, t + u)

def subtotal (q : ℚ) := steps (.lit q) + steps (.sub (.lit 0) (.lit q))

theorem classify_spec (q : ℚ) :
    classify q = some (decide (0 < q), decide (q < 0), decide (q = 0), subtotal q) := by
  rw [classify, test_spec, test_spec]
  rcases lt_trichotomy q 0 with h | h | h
  · simp [val, subtotal, h.not_ge, h.ne, h, h.not_gt, h.le]
  · simp [val, subtotal, h]
  · simp [val, subtotal, h.not_ge, h.ne', h, h.not_gt, h.le]

/-- A literal subtracted from zero uses just one difference node, so a
direct expansion suffices even though the syntactic weight adds eight. -/
theorem negative_bound (q : ℚ) :
    steps (.sub (.lit 0) (.lit q)) ≤ FractionCost.limit (EncodingSize.rational q + 6) := by
  simp only [steps, charge, weight, show EncodingSize.rational 0 = 2 by rfl,
    diffCost, timesCost, plusCost, Binary.doubleCost, WordFrame.budget, FrameAdder.budget,
    loadCost, show (-1 : ℤ).natAbs.size = 1 by decide, Int.natAbs_natCast,
    show (0 : ℚ).num.natAbs.size = 0 by rfl, show (0 : ℚ).den.size = 1 by rfl,
    FractionCost.limit]
  have hw := EncodingSize.rational_eq q
  ring_nf
  omega

theorem subtotal_bound (q : ℚ) (k : ℕ) (h : EncodingSize.rational q ≤ k) :
    subtotal q ≤ 2 * FractionCost.limit (k + 6) := by
  rw [subtotal, two_mul]
  exact Nat.add_le_add
    ((FractionCost.bound _).trans (FractionCost.mono (by rw [weight]; omega)))
    ((negative_bound q).trans (FractionCost.mono (by omega)))

variable (A : Matrix (Fin m) (Fin (n + 1)) ℚ)

def scan : List (Fin m) → Option (List (Fin m) × List (Fin m) × List (Fin m) × ℕ)
  | [] => some ([], [], [], 0)
  | i :: is => do
    let (p,r,z,t) ← classify (A i (Fin.last n))
    let (ps,rs,zs,u) ← scan is
    return ((if p then i :: ps else ps), (if r then i :: rs else rs),
      (if z then i :: zs else zs), t + u)

theorem scan_spec (ids : List (Fin m)) :
    scan A ids = some (
      ids.filter (fun i ↦ decide (0 < A i (Fin.last n))),
      ids.filter (fun i ↦ decide (A i (Fin.last n) < 0)),
      ids.filter (fun i ↦ decide (A i (Fin.last n) = 0)),
      (ids.map fun i ↦ subtotal (A i (Fin.last n))).sum) := by
  induction ids with
  | nil => rfl
  | cons i is ih => simp [scan, classify_spec, ih, List.filter_cons]

def rows : Option (List (Projection.Index m) × ℕ) := do
  let (ps,rs,zs,t) ← scan A (List.finRange m)
  return ((ps ×ˢ rs).map Sum.inl ++ zs.map Sum.inr, t)

def cost := ((List.finRange m).map fun i ↦ subtotal (A i (Fin.last n))).sum

theorem execution : rows A = some (Projection.rows A, cost A) := by
  rw [rows, scan_spec]
  rfl

theorem tight_bound (k : ℕ) (h : ∀ i, EncodingSize.rational (A i (Fin.last n)) ≤ k) :
    cost A ≤ m * (2 * FractionCost.limit (k + 6)) := by
  have aux (ids : List (Fin m)) :
      (ids.map fun i ↦ subtotal (A i (Fin.last n))).sum ≤
        ids.length * (2 * FractionCost.limit (k + 6)) := by
    induction ids with
    | nil => simp
    | cons i is ih =>
      rw [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul, Nat.add_comm (_ * _)]
      exact Nat.add_le_add (subtotal_bound _ k (h i)) ih
  simpa only [List.length_finRange] using aux (List.finRange m)

theorem bound (k : ℕ) (h : ∀ i, EncodingSize.rational (A i (Fin.last n)) ≤ k) :
    cost A ≤ m * (2 * FractionCost.limit (k + 8)) :=
  (tight_bound A k h).trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
    (FractionCost.mono (by omega))))

end FlatnessBits.ProjectionSigns
