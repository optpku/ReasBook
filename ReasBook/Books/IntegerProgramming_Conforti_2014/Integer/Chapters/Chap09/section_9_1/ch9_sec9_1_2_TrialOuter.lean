/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_TrialBits

namespace FlatnessBits.TrialOuter
open Binary BitRoutine VertexQuotient VertexTest
open scoped Matrix
attribute [local irreducible] TrialBits.le GaugeProduct.difference SimplexRows.dot
variable {m n : ℕ} (C : Matrix (Fin n) (Fin n) ℚ) (a : Fin n → ℚ)

def coordinate (i : Fin n) := SimplexRows.dot (fun k => literal (C i k))
  (fun k => GaugeProduct.difference (RowCombine.atField k) (literal (a k)))

theorem component (y : Fin n → ℚ) (i : Fin n) :
    (coordinate C a i).Emits (VertexFields.point y) (rational ((C *ᵥ (y-a)) i)) :=
  SimplexRows.evaluated _ _ (C i) (y-a) (fun _ => constantQ _ _)
    (fun k => GaugeProduct.minus (VertexFields.entry y k) (constantQ _ _))

def single := TrialBits.le (GaugeProduct.sum (fun i => TrialBits.sqr (coordinate C a i))) (literal 1)

theorem one (y : Fin n → ℚ) : (single C a).Emits (VertexFields.point y) [inside C a y] :=
  TrialBits.compare (GaugeProduct.summed _ (fun i => ((C *ᵥ (y-a)) i)^2)
    (fun i => TrialBits.squared (component C a y i))) (constantQ 1 _)

variable (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)

theorem agrees : VertexTest.check A b C a = (VertexList.points A b).all (inside C a) := by
  apply Bool.eq_iff_iff.mpr
  rw [check_iff_rows,List.all_eq_true,VertexList.points]
  constructor
  · intro h y hy
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hy
    obtain ⟨hd,hf⟩ := Bool.and_eq_true_iff.mp (List.mem_filter.mp hr).2
    exact (inside_iff _ _ _).mpr (h r (isUnit_iff_ne_zero.mpr (of_decide_eq_true hd))
      ((feasible_iff _ _ _).mp hf))
  · intro h r hd hf
    apply (inside_iff _ _ _).mp
    apply h
    exact List.mem_map.mpr ⟨r,List.mem_filter.mpr ⟨tuples_mem r,
      Bool.and_eq_true_iff.mpr ⟨decide_eq_true hd.ne_zero,(feasible_iff _ _ _).mpr hf⟩⟩,rfl⟩

def routine := (VertexProgram.routine n).seq (TrialBits.every (single C a))

theorem emitted : (routine C a).Emits (system A b) [VertexTest.check A b C a] := by
  rw [agrees]
  exact chain (VertexProgram.emitted A b)
    (TrialBits.all VertexFields.point _ (inside C a) (one C a))

end FlatnessBits.TrialOuter
