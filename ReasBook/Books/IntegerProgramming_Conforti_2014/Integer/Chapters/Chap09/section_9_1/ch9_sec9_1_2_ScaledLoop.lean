/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_ScaledScan
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_WordGrid

/-! The runtime path obtains its grid from the word quotient evaluator
and its candidate from the signed word checks. The stopping level is used
only to prove termination and to describe the precise summation range. -/
namespace FlatnessBits.ScaledLoop
open RationalGrid RoundingSearch ScaledInspect
variable {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)

def table (d j : ℕ) := (WordGrid.run d j).get (by rw [WordGrid.execution]; rfl)

theorem table_spec (d j : ℕ) : table d j = (grid d j,WordGrid.cost j) :=
  Option.get_of_eq_some _ (WordGrid.execution d j)

def stage (k : ℕ) : (Option (Data n) × ℕ) × ℕ :=
  let (xs,t) := table n k
  let (r,u) := ScaledScan.scan A b xs
  (r,t+u)

def count (j : ℕ) := (RoundingLoop.scan A b (grid n j)).2
def ticks (j : ℕ) := WordGrid.cost j + ScaledScan.prefixCost A b (grid n j)

variable (hi : (interior (rational_matrix_polyhedron A b)).Nonempty)
    (hk : IsCompact (rational_matrix_polyhedron A b))

include hi hk in
theorem stage_spec (k : ℕ) :
    stage A b k = (((trial A b k).map scaled,count A b k),ticks A b k) := by
  simp only [stage,table_spec,ScaledScan.execution A b hi hk,
    (RoundingLoop.scan_spec A b (grid n k)).1,trial,count,ticks]

include hi hk in
theorem next {k : ℕ} (h : k ≤ level A b hi hk)
    (he : (stage A b k).1.1 = none) : k+1 ≤ level A b hi hk := by
  apply RoundingLoop.advance A b hi hk h
  rw [(RoundingLoop.scan_spec _ _ _).1]
  simpa only [stage_spec A b hi hk,Option.map_eq_none_iff] using he

def loop (k : ℕ) (h : k ≤ level A b hi hk) : (Data n × ℕ) × ℕ :=
  match he : stage A b k with
  | ((some p,c),t) => ((p,c),t)
  | ((none,c),t) =>
    let z := loop (k+1) (next A b hi hk h (by rw [he]))
    ((z.1.1,c+z.1.2),t+z.2)
termination_by level A b hi hk - k
decreasing_by
  have := next A b hi hk h (by rw [he])
  omega

theorem execution (k : ℕ) (h : k ≤ level A b hi hk) :
    loop A b hi hk k h =
      ((scaled (generate A b hi hk),∑ j ∈ Finset.Ico k (level A b hi hk + 1), count A b j),
        ∑ j ∈ Finset.Ico k (level A b hi hk + 1), ticks A b j) := by
  rw [loop]
  have e := stage_spec A b hi hk k
  by_cases he : k = level A b hi hk
  · subst k
    rw [(first A b hi hk).1] at e
    split <;> rename_i hs <;> rw [hs] at e
    · simpa using e
    · simp at e
  · have hl := Nat.lt_of_le_of_ne h he
    rw [(first A b hi hk).2 k hl] at e
    split <;> rename_i hs <;> rw [hs] at e
    · simp at e
    · have hc := (Prod.mk.inj (Prod.mk.inj e).1).2
      have ht := (Prod.mk.inj e).2
      have hj : k < level A b hi hk + 1 := Nat.lt_succ_of_le h
      rw [execution (k+1) hl, hc,ht]
      simp only [Finset.sum_eq_sum_Ico_succ_bot hj]
termination_by level A b hi hk - k

theorem count_spec (k : ℕ) (h : k ≤ level A b hi hk) :
    (∑ j ∈ Finset.Ico k (level A b hi hk + 1), count A b j) =
      (RoundingLoop.loop A b hi hk k h).2 := by
  rw [(RoundingLoop.loop_spec A b hi hk k h).2,Finset.sum_Ico_succ_top h]
  refine congrArg (· + count A b (level A b hi hk)) (Finset.sum_congr rfl ?_)
  intro i hi'
  rw [count,RoundingLoop.failed A b ((first A b hi hk).2 _ (Finset.mem_Ico.mp hi').2)]

end FlatnessBits.ScaledLoop
