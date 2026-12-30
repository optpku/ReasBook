/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_VertexConstraint

namespace FlatnessBits.VertexFeasible
open Binary BitRoutine GraphJoin RecordBroadcast VertexConstraint VertexRows
open FieldBranch (branch tag selected tagged)
open scoped Matrix
attribute [local irreducible] violated VertexRows.broadcast
variable {m n : ℕ} {p : BitRoutine} {s : Bits}

def flip := branch (tag true erase) (tag false erase)

theorem flipped (w : Bool) : flip.Emits [w] [!w] := by
  apply selected
  cases w <;> exact tagged _ (a := erase) ⟨1,rfl⟩

def test (p : BitRoutine) (f : Fin n → BitRoutine) :=
  (VertexRows.broadcast n p).seq ((each (violated p f)).seq (FlagInterval.seen.seq flip))

theorem none (f : Fin m → Bool) :
    (!((List.finRange m).flatMap (fun i => [f i])).any id) = decide (∀ i, f i = false) := by
  apply Bool.eq_iff_iff.mpr
  simp [List.any_eq_false]

theorem checked (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)
    (f : Fin n → BitRoutine) (v : Fin n → ℚ) (hp : p.Emits s (system A b))
    (hv : ∀ k, (f k).Emits s (rational (v k))) :
    (test p f).Emits s [VertexTest.feasible A b v] := by
  let g := fun i => decide (b i < (A *ᵥ v) i)
  have h := traverse (RowFamily.record s) (fun i => [g i]) (List.finRange m)
    (violation A b f v hp hv)
  have he : (!((List.finRange m).flatMap (fun i => [g i])).any id) =
      VertexTest.feasible A b v := by
    rw [none]
    simp [g,VertexTest.feasible]
  rw [← he]
  exact chain (records A b hp) (chain h (chain (FlagInterval.any_spec _) (flipped _)))

end FlatnessBits.VertexFeasible
