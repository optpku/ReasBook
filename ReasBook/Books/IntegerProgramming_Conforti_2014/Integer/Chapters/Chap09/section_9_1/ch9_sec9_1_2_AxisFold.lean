/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_AxisSum

/-! The number of summands and the number of Boolean tests are read at
run time. Both empty traversals have their usual neutral value. -/
namespace FlatnessBits.AxisFold
open Binary BitRoutine AxisVisit QueueCount VertexTuples
attribute [local irreducible] AxisSum.routine AxisVisit.table AxisVisit.each GaugeProduct.product
variable {s : Bits} {count f g : BitRoutine} {n : ℕ}

def total (count f : BitRoutine) := (table count f).seq AxisSum.routine

theorem summed (hc : count.Emits s (marks n)) (u : Fin n → ℚ)
    (hu : ∀ i, f.Emits (natural i.val ++ s) (rational (u i))) :
    (total count f).Emits s (rational (∑ i, u i)) := by
  have h := AxisSum.summed (List.ofFn u)
  rw [List.sum_ofFn] at h
  refine chain (table_spec hc (rational ∘ u) hu) ?_
  simpa only [blocks,AxisSum.tape,List.ofFn_eq_map,List.flatMap_map,
    Function.comp_def] using h

def dot (count f g : BitRoutine) := total count (GaugeProduct.product f g)

theorem evaluated (hc : count.Emits s (marks n)) (u v : Fin n → ℚ)
    (hu : ∀ i, f.Emits (natural i.val ++ s) (rational (u i)))
    (hv : ∀ i, g.Emits (natural i.val ++ s) (rational (v i))) :
    (dot count f g).Emits s (rational (u ⬝ᵥ v)) :=
  summed hc (fun i => u i * v i) (fun i => GaugeProduct.times (hu i) (hv i))

def every (count f : BitRoutine) := (each count f).seq RowBounded.allTrue

theorem verified (hc : count.Emits s (marks n)) (P : Fin n → Prop) [DecidablePred P]
    (h : ∀ i, f.Emits (natural i.val ++ s) [decide (P i)]) :
    (every count f).Emits s [decide (∀ i, P i)] := by
  refine chain (each_spec hc _ h) ?_
  let a := fun i => decide (P i)
  have he : ∀ xs : List (Fin n), xs.flatMap (fun i => [a i]) = xs.map a := by
    intro xs
    induction xs <;> simp_all only [List.flatMap_nil,List.map_nil,List.flatMap_cons,
      List.map_cons,List.singleton_append]
  have e := run_mono (UniformBits.execution true ((List.finRange n).map a))
    (UniformBits.bound true _)
  have eq : ((List.finRange n).map a).all (fun b => b == true) = decide (∀ i, P i) := by
    apply Bool.eq_iff_iff.mpr
    simp [List.all_eq_true,a]
  rw [eq] at e
  rw [he]
  exact ⟨_,e⟩

end FlatnessBits.AxisFold
