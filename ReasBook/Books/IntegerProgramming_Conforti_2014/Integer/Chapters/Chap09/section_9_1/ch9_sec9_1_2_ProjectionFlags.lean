/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_ColumnPass
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_ProjectionPairs
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_BitProduct
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_MaskBit

/-! From one sign table to an ordered flag for every possible projected
row. Every copy, extraction, reversal and product is executed on the two
stacks. The input sign table is consumed by the program. -/
namespace FlatnessBits.ProjectionFlags
open Binary ProjectionPairs
open BitRoutine (chain first second dup rev duplicate from_solver)

def takeBit (j : Fin 3) : BitRoutine :=
  ⟨MaskBit.code j,MaskBit.fuel,⟨(MaskBit.solver j).bound,MaskBit.fuel_eq j⟩⟩

def outer : BitRoutine :=
  ⟨BitProduct.code,BitProduct.fuel,⟨BitProduct.solver.bound,BitProduct.fuel_eq⟩⟩

theorem one (j : Fin 3) (xs : List ℚ) :
    (takeBit j).Emits (xs.flatMap RecordSign.result) (xs.map (MaskBit.get j)) :=
  from_solver rfl (MaskBit.fuel_eq j) (MaskBit.produces j xs)

theorem matrix (x y : Bits) :
    outer.Emits (frame y.reverse ++ x) (BitProduct.product x y) :=
  from_solver rfl BitProduct.fuel_eq (BitProduct.produces x y)

variable {m n : ℕ} (A : Matrix (Fin m) (Fin (n + 1)) ℚ)

theorem positive : (takeBit 0).Emits (ProjectionMasks.masks A) (pos A) := by
  have h := one 0 ((List.finRange m).map fun i ↦ A i (Fin.last n))
  rw [List.flatMap_map,List.map_map] at h
  exact h

theorem negative : (takeBit 1).Emits (ProjectionMasks.masks A) (neg A) := by
  have h := one 1 ((List.finRange m).map fun i ↦ A i (Fin.last n))
  rw [List.flatMap_map,List.map_map] at h
  exact h

theorem zero : (takeBit 2).Emits (ProjectionMasks.masks A) (zeros A) := by
  have h := one 2 ((List.finRange m).map fun i ↦ A i (Fin.last n))
  rw [List.flatMap_map,List.map_map] at h
  exact h

def cross : BitRoutine :=
  duplicate.seq ((takeBit 0).tail.seq ((BitRoutine.head true (takeBit 1)).seq
    ((BitRoutine.head true BitRoutine.reverse).seq outer)))

theorem cross_spec : cross.Emits (ProjectionMasks.masks A) (pairs A) := by
  have h₁ := dup (ProjectionMasks.masks A)
  have h₂ := second (ProjectionMasks.masks A) (positive A)
  have h₃ := first true (pos A) (negative A)
  have h₄ := first true (pos A) (rev (neg A))
  exact chain h₁ (chain h₂ (chain h₃ (chain h₄ (matrix (pos A) (neg A)))))

def flags : BitRoutine :=
  duplicate.seq ((takeBit 2).tail.seq (BitRoutine.head false cross))

theorem flags_spec : flags.Emits (ProjectionMasks.masks A) (bits A) :=
  chain (dup _) (chain (second _ (zero A)) (first false _ (cross_spec A)))

def program (n : ℕ) : BitRoutine :=
  ColumnPass.onSigns (n+1) (ColumnSelection.atCol n) false flags

theorem produces (b : Fin m → ℚ) : (program n).Emits (system A b) (bits A) :=
  ColumnPass.onLast b A (flags_spec A)

theorem measured (b : Fin m → ℚ) :
    ∃ t, run (program n).code (system A b) ((program n).fuel (system A b).length) =
        some (bits A,t) ∧
      m*m+m < t ∧ t ≤ (program n).fuel (system A b).length := by
  simpa only [bits_length] using BitRoutine.measured (produces A b)

end FlatnessBits.ProjectionFlags
