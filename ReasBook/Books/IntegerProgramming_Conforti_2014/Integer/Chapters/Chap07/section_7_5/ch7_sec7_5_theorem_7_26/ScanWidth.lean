/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap07.section_7_5.ch7_sec7_5_theorem_7_26.BoundedSeparation

/-! A sequential row separator must actually read every row on any
feasible query. The description that witnesses Definition 7.24 may be a
different one. We derive all size bounds for the executed scan. -/
open private QueryBits.accumulate QueryBits.step QueryBits.Acc QueryBits.Acc.cost QueryBits.Acc.width from IntegerProgramming_Conforti_2014.Integer.Chapters.Chap07.section_7_5.ch7_sec7_5_theorem_7_26.Cost

namespace EllipsoidCut.Grid.Slack
open EncodingSize FixedQuery
open Homogeneous
open scoped Matrix
variable {n m : ℕ}

lemma dot_reads (x y : Vec n) : rationalVector y ≤ (QueryBits.dot x y).2 := by
  apply le_trans _ (Nat.le_add_right (QueryBits.Acc.cost (QueryBits.accumulate x y)) _)
  induction n with
  | zero => simp [rationalVector_eq_sum]
  | succ n ih =>
    have h := ih (tail x) (tail y)
    rw [split_bits,QueryBits.accumulate]
    simp only [QueryBits.step]
    change _ ≤ QueryBits.Acc.cost (QueryBits.accumulate (tail x) (tail y)) + _
    omega

lemma lt_reads (x y : ℚ) : rational x ≤ (QueryBits.lt x y).2 := by
  simp only [QueryBits.lt]
  omega

def Scan (P : Set (V n)) (p : Plan n) : Prop :=
  ∃ m : ℕ, ∃ A : Matrix (Fin m) (Fin n) ℚ, ∃ b : Fin m → ℚ,
    P = rational_matrix_polyhedron A b ∧ p = table A b

lemma reads (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)
    {x : Vec n} (h : realVec x ∈ rational_matrix_polyhedron A b)
    (l : List (Fin m)) :
    let w := ((rows A b l).run x).2
    l.length ≤ w ∧ ∀ i ∈ l, rationalVector (A i)+rational (b i) ≤ w := by
  induction l with
  | nil => simp
  | cons i l ih =>
    have hh := (mem_rational_matrix_polyhedron A b _).mp h i
    change realVec (A i) ⬝ᵥ realVec x ≤ (b i:ℝ) at hh
    rw [dotProduct_comm,← cast_dot] at hh
    have hn : ¬ (QueryBits.lt (b i) (QueryBits.dot x (A i)).1).1 = true := by
      rw [QueryBits.lt_iff,QueryBits.dot_eq,not_lt]
      exact_mod_cast hh
    simp only [rows,Plan.run,if_neg hn,List.length_cons,List.mem_cons]
    obtain ⟨hl,hr⟩ := ih
    refine ⟨by omega,fun j hj => ?_⟩
    rcases hj with rfl|hj
    · have hd := dot_reads x (A j)
      have ht := lt_reads (b j) (QueryBits.dot x (A j)).1
      omega
    · exact (hr j hj).trans (Nat.le_add_left _ _)

lemma width (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ) {x : Vec n}
    (h : realVec x ∈ rational_matrix_polyhedron A b)
    {U : ℕ} (hu : ((table A b).run x).2 ≤ U) :
    m ≤ U ∧ (∀ i j, rational (A i j) ≤ U) ∧ ∀ i, rational (b i) ≤ U := by
  obtain ⟨hm,hr⟩ := reads A b h (List.finRange m)
  rw [List.length_finRange] at hm
  have hw (i) := (hr i (by simp)).trans hu
  exact ⟨hm.trans hu,fun i j => (coord_bits _ j).trans ((Nat.le_add_right _ _).trans (hw i)),
    fun i => (Nat.le_add_left _ _).trans (hw i)⟩

lemma small_query {ι : Type*} {len dim : ι → ℕ} {P : ∀ i, Set (V (dim i))}
    (h : IsWellDescribedFamily len dim P) (hb : ∀ i, Bornology.IsBounded (P i))
    (hne : ∀ i, (P i).Nonempty) (p : ∀ i, Plan (dim i))
    (π : Polynomial ℕ) (speed : ∀ i x, ((p i).run x).2 ≤ π.eval (len i+rationalVector x)) :
    ∃ ρ : Polynomial ℕ, ∀ i, ∃ x : Vec (dim i),
      realVec x ∈ P i ∧ ((p i).run x).2 ≤ ρ.eval (len i) := by
  obtain ⟨a,ha⟩ := family_generators h
  refine ⟨π.comp (Polynomial.X+a),fun i => ?_⟩
  obtain ⟨k,v,e,w,_⟩ := ha i (hb i)
  have ne : (Set.range (fun j => realVec (v j))).Nonempty := by
    by_contra! he
    have hh := hne i
    rw [e,he,convexHull_empty] at hh
    exact Set.not_nonempty_empty hh
  obtain ⟨_,j,rfl⟩ := ne
  refine ⟨v j,by rw [e]; exact subset_convexHull ℝ _ ⟨j,rfl⟩,?_⟩
  rw [Polynomial.eval_comp,Polynomial.eval_add,Polynomial.eval_X]
  exact (speed i _).trans (poly_mono π (Nat.add_le_add_left (w j) _))

end EllipsoidCut.Grid.Slack
