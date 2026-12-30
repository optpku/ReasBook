/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_TableSigns
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_5.ch9_sec9_5_exercise_9_10_Projection

/-! Recover the ordered Fourier–Motzkin row tags from the three-bit
verdicts on the last column. This decoder is a list-level specification. -/
namespace FlatnessBits.ProjectionMasks
variable {m n : ℕ}

def masks (A : Matrix (Fin m) (Fin (n + 1)) ℚ) : Bits :=
  (List.finRange m).flatMap fun i ↦ RecordSign.result (A i (Fin.last n))

/-- Consume exactly one positive/negative/zero triple per supplied index.
Incomplete and trailing triples fail. -/
def scan : List (Fin m) → Bits → Option (List (Fin m) × List (Fin m) × List (Fin m))
  | [], [] => some ([], [], [])
  | i :: is, p :: r :: z :: rest => do
    let (ps,rs,zs) ← scan is rest
    return ((if p then i :: ps else ps), (if r then i :: rs else rs), (if z then i :: zs else zs))
  | _, _ => none

def recover (m : ℕ) (bs : Bits) : Option (List (Projection.Index m)) := do
  let (ps,rs,zs) ← scan (List.finRange m) bs
  return ((ps ×ˢ rs).map Sum.inl ++ zs.map Sum.inr)

theorem scan_spec (v : Fin m → ℚ) (ids : List (Fin m)) :
    scan ids (ids.flatMap fun i ↦ RecordSign.result (v i)) = some (
      ids.filter (fun i ↦ decide (0 < v i)), ids.filter (fun i ↦ decide (v i < 0)),
      ids.filter (fun i ↦ decide (v i = 0))) := by
  induction ids with
  | nil => rfl
  | cons i is ih =>
    rw [List.flatMap_cons, RecordSign.result]
    simp only [List.cons_append, List.nil_append, scan, ih, Option.bind_eq_bind,
      Option.bind, Option.pure_def, List.filter_cons]

variable (A : Matrix (Fin m) (Fin (n + 1)) ℚ)

theorem masks_length : (masks A).length = 3 * m := by
  have aux (ids : List (Fin m)) :
      (ids.flatMap fun i ↦ RecordSign.result (A i (Fin.last n))).length = 3 * ids.length := by
    induction ids with
    | nil => rfl
    | cons i ids ih =>
      rw [List.flatMap_cons, List.length_append, ih, List.length_cons, Nat.mul_succ, Nat.add_comm]
      rfl
  simpa only [List.length_finRange] using aux (List.finRange m)

theorem execution : recover m (masks A) = some (Projection.rows A) := by
  rw [recover, masks, scan_spec (fun i ↦ A i (Fin.last n))]
  rfl

theorem row_count {rs : List (Projection.Index m)} (h : recover m (masks A) = some rs) :
    rs.length ≤ m * m + m := by
  rw [execution, Option.some.injEq] at h
  exact h ▸ Projection.row_count A

theorem readback {bs : Bits} (h : bs = masks A) :
    recover m bs = some (Projection.rows A) ∧ bs.length = 3 * m ∧
      (Projection.rows A).length ≤ m * m + m := by
  subst bs
  exact ⟨execution A, masks_length A, Projection.row_count A⟩

end FlatnessBits.ProjectionMasks
