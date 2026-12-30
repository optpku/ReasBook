/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap02.section_2_14.ch2_sec2_14_definition_2_64.Time

/-! Semantics of the actual emitted arrays. When the binary program
is feasible, both maxima exist and the sets of maximizers coincide. -/
namespace Penalty233
open PenalizedQuadraticRelaxation Matrix Finset
variable {m n : ℕ}

def region (z : Data m n) : Set (Fin n → ℝ) :=
  {x | (view z.rows).map (Int.castRingHom ℝ) *ᵥ x ≤ (fun i => (z.rhs.get i : ℝ)) ∧
    ∀ j, (z.lo.get j : ℝ) ≤ x j ∧ x j ≤ (z.hi.get j : ℝ)}

def value (z : Data m n) (x : Fin n → ℝ) :=
  (∑ j, (z.linear.get j : ℝ)*x j) +
    ∑ i, ∑ j, x i*(view z.Q i j : ℝ)*x j

def Best (z : Data m n) (x : Fin n → ℝ) :=
  x ∈ region z ∧ ∀ y ∈ region z, value z y ≤ value z x

variable (A : Matrix (Fin m) (Fin n) ℤ) (b : Fin m → ℤ) (c : Fin n → ℤ)

def BinaryBest (x : Fin n → ℝ) :=
  x ∈ ZeroOneLinearProgram.feasibleSet c A b ∧
  ∀ y ∈ ZeroOneLinearProgram.feasibleSet c A b,
    ZeroOneLinearProgram.objectiveValue c y ≤ ZeroOneLinearProgram.objectiveValue c x

theorem region_eq : region (build A b c).1 = feasibleSet A b := by
  ext x
  simp only [region,Set.mem_setOf_eq,mem_feasibleSet_iff,rows_eq,rhs_eq,lo_eq,hi_eq,
    Int.cast_zero,Int.cast_one]

theorem value_eq (x : Fin n → ℝ) :
    value (build A b c).1 x = objectiveValue c (coefficient A c) x := by
  have eq (i : Fin n) :
      (∑ j, x i*(view (build A b c).1.Q i j : ℝ)*x j) =
        x i * (coefficient A c : ℝ) * x i := by
    rw [Finset.sum_eq_single i]
    · simp [quad_eq,computes]
    · intro j _ ne; simp [quad_eq,Ne.symm ne]
    · simp
  simp only [value,eq,linear_eq,computes,Int.cast_sub,objectiveValue_def,dotProduct,
    Finset.mul_sum,← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring

lemma compact : IsCompact (feasibleSet A b) := by
  let R := A.map (Int.castRingHom ℝ)
  let u := fun i => (b i : ℝ)
  have hc : Continuous (fun x : Fin n → ℝ => R *ᵥ x) := by
    apply continuous_pi
    intro i
    simp only [Matrix.mulVec,dotProduct]
    fun_prop
  have he : feasibleSet A b = Set.Icc (0 : Fin n → ℝ) 1 ∩ {x | R *ᵥ x ≤ u} := by
    ext x
    rw [mem_feasibleSet_iff,Set.mem_inter_iff,Set.mem_Icc]
    simp only [Set.mem_setOf_eq,Pi.le_def,Pi.zero_apply,Pi.one_apply,forall_and,R,u]
    tauto
  rw [he]
  exact isCompact_Icc.inter_right (isClosed_le hc continuous_const)

theorem attained (hne : (ZeroOneLinearProgram.feasibleSet c A b).Nonempty) :
    ∃ x, Best (build A b c).1 x := by
  obtain ⟨x,hx⟩ := hne
  unfold Best
  rw [region_eq]
  refine (compact A b).exists_isMaxOn (f := value (build A b c).1)
    ⟨x,zeroOneFeasibleSet_subset_feasibleSet c A b hx⟩ ?_
  apply Continuous.continuousOn
  unfold value
  fun_prop

theorem recovers (hne : (ZeroOneLinearProgram.feasibleSet c A b).Nonempty)
    {x} (hx : Best (build A b c).1 x) : BinaryBest A b c x := by
  simp only [Best,region_eq,value_eq] at hx
  exact PenalizedQuadraticRelaxation.exercise_2_33 A b c hne hx.1 hx.2

theorem optimum_iff (hne : (ZeroOneLinearProgram.feasibleSet c A b).Nonempty) (x) :
    Best (build A b c).1 x ↔ BinaryBest A b c x := by
  refine ⟨recovers A b c hne,?_⟩
  intro hx
  obtain ⟨y,hy⟩ := attained A b c hne
  have h := recovers A b c hne hy
  refine ⟨by rw [region_eq]; exact zeroOneFeasibleSet_subset_feasibleSet c A b hx.1,?_⟩
  intro z hz
  apply (hy.2 z hz).trans
  rw [value_eq,value_eq,
    objectiveValue_eq_zeroOneLinearProgram_objectiveValue_of_binary
      (ZeroOneLinearProgram.mem_feasibleSet_iff.mp h.1).2,
    objectiveValue_eq_zeroOneLinearProgram_objectiveValue_of_binary
      (ZeroOneLinearProgram.mem_feasibleSet_iff.mp hx.1).2]
  exact hx.2 y h.1

theorem exercise_2_33 (i : Input) :
    let y := transform.toFun i
    y.2.2.M = coefficient i.A i.c ∧
    transform.runtime i ≤ timePoly.eval (bits i.A i.b i.c) ∧
    written y.2.2 ≤ outputPoly.eval (bits i.A i.b i.c) ∧
    ((ZeroOneLinearProgram.feasibleSet i.c i.A i.b).Nonempty →
      (∃ x, Best y.2.2 x) ∧ ∀ x, Best y.2.2 x ↔ BinaryBest i.A i.b i.c x) :=
  ⟨penalty_eq i.A i.b i.c,transform.runtime_le i,transform.outputSize_le i,
    fun h => ⟨attained i.A i.b i.c h,optimum_iff i.A i.b i.c h⟩⟩

end Penalty233

namespace Penalty233
open PenalizedQuadraticRelaxation Matrix

/-- Why the parenthetical feasibility clause matters. The two rows force
x = 1/2. This is an attained optimum of the emitted QP and not a binary
feasible point, regardless of the size of the penalty. -/
theorem feasibility_clause :
    let A : Matrix (Fin 2) (Fin 1) ℤ := !![2; -2]
    let b : Fin 2 → ℤ := ![1,-1]
    let c : Fin 1 → ℤ := 0
    Best (build A b c).1 (fun _ => 1/2) ∧
      ¬ (ZeroOneLinearProgram.feasibleSet c A b).Nonempty := by
  intro A b c
  have unique (x : Fin 1 → ℝ) (h : x ∈ region (build A b c).1) : x = fun _ => 1/2 := by
    rw [region_eq,mem_feasibleSet_iff] at h
    have u := h.1 0
    have l := h.1 1
    norm_num [A,b,mulVec,dotProduct] at u l
    funext i
    fin_cases i
    norm_num
    linarith
  constructor
  · constructor
    · rw [region_eq,mem_feasibleSet_iff]
      constructor
      · intro i; fin_cases i <;> norm_num [A,b,mulVec,dotProduct]
      · intro i; norm_num
    · intro y hy
      rw [unique y hy]
  · rintro ⟨x,hx⟩
    have h := zeroOneFeasibleSet_subset_feasibleSet c A b hx
    rw [← region_eq A b c] at h
    have e := (ZeroOneLinearProgram.mem_feasibleSet_iff.mp hx).2 0
    rw [unique _ h] at e
    norm_num at e

end Penalty233
