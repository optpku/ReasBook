/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_AxisScale

namespace FlatnessBits.SystemScale
open BitRoutine FieldOps GraphJoin InputAxis AxisScale FlatnessGeometry
open AxisVisit (each each_spec)
attribute [local irreducible] AxisScale.entry FieldOffset.offset InputAxis.height InputAxis.breadth
variable {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)

def row (back : Bool) := each (drop.seq breadth) (entry back)
def coefficients (back : Bool) := each height (row back)
def rhs := each height FieldOffset.offset
def routine (back : Bool) := together GraphJoin.take (together (coefficients back) rhs)

theorem vector (back : Bool) (i : Fin m) :
    (row back).Emits (natural i.val ++ system A b) (rationals ((scalar back n • A) i)) := by
  have hc := chain (dropped i.val.bits (system A b))
    (columns A b (.inl (Nat.zero_le _ |>.trans_lt i.isLt)))
  rw [← FramePair.natural_frame] at hc
  rw [rationals,List.ofFn_eq_map,List.flatMap_map]
  exact each_spec hc _ (entry_ok A b back i)

theorem matrix (back : Bool) :
    (coefficients back).Emits (system A b)
      ((List.ofFn (fun i => (scalar back n • A) i)).flatMap rationals) := by
  rw [List.ofFn_eq_map,List.flatMap_map]
  exact each_spec (rows A b) _ (vector A b back)

theorem centered : rhs.Emits (system A b) (rationals b) := by
  rw [rationals,List.ofFn_eq_map,List.flatMap_map]
  exact each_spec (rows A b) _ (SystemOffsets.rhs A b)

theorem emitted (back : Bool) :
    (routine back).Emits (system A b) (system (scalar back n • A) b) := by
  have h : GraphJoin.take.Emits (system A b) (natural m ++ natural n) := by
    rw [SystemOffsets.layout]
    exact GraphJoin.take_spec _ _ _
  have he := concat h (concat (matrix A b back) (centered A b))
  simpa only [routine,system,List.append_assoc] using he

variable (M : Matrix (Fin n) (Fin n) ℚ) (a : Fin n → ℚ)

theorem inward :
    (routine false).Emits (system M a) (system (innerMatrix M) a) :=
  emitted M a false

theorem outward :
    (routine true).Emits (system (innerMatrix M) a) (system M a) := by
  have he := emitted (innerMatrix M) a true
  have hh : scalar true n • innerMatrix M = M := by
    change ((n : ℚ) + 1)⁻¹ • (((n : ℚ) + 1) • M) = M
    exact inv_smul_smul₀ (by positivity) M
  rwa [hh] at he

end FlatnessBits.SystemScale
