/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import Mathlib

/- The book includes all box constraints in Ax ≥ b. We store them separately
to avoid requiring designated row numbers for the 2n bounds. -/
namespace SheraliAdams

structure System (n : ℕ) where
  m : ℕ
  A : Matrix (Fin m) (Fin n) ℝ
  b : Fin m → ℝ

variable {n : ℕ}

/-- Homogenized inequalities, with mass w. -/
def System.rows (P : System n) (w : ℝ) (x : Fin n → ℝ) : Prop :=
  (∀ j, 0 ≤ x j ∧ x j ≤ w) ∧
  ∀ r, P.b r * w ≤ ∑ j, P.A r j * x j

def System.points (P : System n) : Set (Fin n → ℝ) :=
  {x | P.rows 1 x}

abbrev Moment (n : ℕ) := Finset (Fin n) → ℝ

/-- Expand the factors (1-x_j) and use union to reduce powers x_i²=x_i. -/
noncomputable def mass (y : Moment n) (I J : Finset (Fin n)) : ℝ :=
  ∑ K ∈ J.powerset, (-1 : ℝ)^K.card * y (I ∪ K)

@[simp] lemma mass_empty (y : Moment n) (I : Finset (Fin n)) :
    mass y I ∅ = y I := by simp [mass]

lemma mass_singleton (y : Moment n) (I : Finset (Fin n)) (j : Fin n) :
    mass y I {j} = y I - y (insert j I) := by
  have pow : ({j} : Finset (Fin n)).powerset = {∅, {j}} := by
    simpa using Finset.powerset_insert (∅ : Finset (Fin n)) j
  rw [mass, pow]
  simp [sub_eq_add_neg]

/-- Precisely the rows in (10.9) after linearization. -/
def Lift (P : System n) (t : ℕ) (y : Moment n) : Prop :=
  ∀ I J : Finset (Fin n), Disjoint I J → 1 ≤ I.card + J.card →
    I.card + J.card ≤ t →
      P.rows (mass y I J) (fun j => mass y (insert j I) J)

lemma System.add_rows {P : System n} {a b : ℝ} {x z : Fin n → ℝ}
    (hx : P.rows a x) (hz : P.rows b z) :
    P.rows (a+b) (fun j => x j + z j) := by
  constructor
  · exact fun j => ⟨add_nonneg (hx.1 j).1 (hz.1 j).1, add_le_add (hx.1 j).2 (hz.1 j).2⟩
  · intro r
    simp only [mul_add, Finset.sum_add_distrib]
    exact add_le_add (hx.2 r) (hz.2 r)

/-- The unmultiplied rows are redundant at every positive level in positive
dimension. Including them also specifies the natural level-zero extension. -/
lemma Lift.base {P : System n} {t : ℕ} {y : Moment n}
    (h : Lift P t y) (ht : 1 ≤ t) (j : Fin n) :
    P.rows (y ∅) (fun k => y {k}) := by
  have a := h {j} ∅ (by simp) (by simp) (by simpa using ht)
  have b := h ∅ {j} (by simp) (by simp) (by simpa using ht)
  have s := System.add_rows a b
  have he (k : Fin n) : ({j,k} : Finset (Fin n)) = {k,j} := Finset.pair_comm _ _
  simpa [mass_singleton, he] using s

end SheraliAdams

open SheraliAdams
variable {n t : ℕ}

/-- R_t uses all subset coordinates. No value is imposed above degree t+1. -/
def sherali_adams_relaxation (P : System n) (t : ℕ) : Set (Moment n) :=
  {y | y ∅ = 1 ∧ P.rows (y ∅) (fun k => y {k}) ∧ Lift P t y}

namespace SheraliAdamsNotation
scoped notation:max "R_{" t "}(" P ")" => sherali_adams_relaxation P t
end SheraliAdamsNotation
open scoped SheraliAdamsNotation

variable {P : System n} {y : Moment n}

/-- The positive levels of the definition coincide with the printed construction. -/
theorem mem_sherali_adams_relaxation_iff (ht : 1 ≤ t) (hn : t ≤ n) :
    y ∈ R_{t}(P) ↔ y ∅ = 1 ∧ Lift P t y :=
  ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, h.2.base ht ⟨0, by omega⟩, h.2⟩⟩

theorem sherali_adams_condition_rows (hy : y ∈ R_{t}(P))
    {I : Finset (Fin n)} (hI : I.card ≤ t) :
    P.rows (y I) (fun j => y (insert j I)) := by
  by_cases hi : I = ∅
  · subst I
    exact hy.2.1
  · have hp := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hi)
    simpa using hy.2.2 I ∅ (by simp) (by simpa using hp) (by simpa using hI)

theorem sherali_adams_coordinate_nonneg (hy : y ∈ R_{t}(P))
    {I : Finset (Fin n)} (hI : I.card ≤ t + 1) : 0 ≤ y I := by
  rcases I.eq_empty_or_nonempty with he|⟨i,hi⟩
  · rw [he,hy.1]; norm_num
  have hcard : (I.erase i).card ≤ t := by rw [Finset.card_erase_of_mem hi]; omega
  simpa [Finset.insert_erase hi] using
    ((sherali_adams_condition_rows hy hcard).1 i).1

theorem sherali_adams_coordinate_monotone (hy : y ∈ R_{t}(P))
    {I J : Finset (Fin n)} (hJI : J ⊆ I) (hI : I.card ≤ t + 1) :
    y I ≤ y J := by
  induction I using Finset.strongInductionOn with
  | _ I ih =>
    by_cases h : I ⊆ J
    · exact le_of_eq (congrArg y (Finset.Subset.antisymm h hJI))
    obtain ⟨i, hi, hj⟩ := Finset.not_subset.mp h
    have hc : (I.erase i).card ≤ t := by rw [Finset.card_erase_of_mem hi]; omega
    have a := ((sherali_adams_condition_rows hy hc).1 i).2
    change y (insert i (I.erase i)) ≤ y (I.erase i) at a
    rw [Finset.insert_erase hi] at a
    exact a.trans (ih _ (Finset.erase_ssubset hi)
      (Finset.subset_erase.mpr ⟨hJI,hj⟩) (by omega))

theorem sherali_adams_coordinate_le_one (hy : y ∈ R_{t}(P))
    {I : Finset (Fin n)} (hI : I.card ≤ t + 1) : y I ≤ 1 :=
  (sherali_adams_coordinate_monotone hy (Finset.empty_subset I) hI).trans_eq hy.1

theorem proposition_10_12_i (hy : y ∈ R_{t}(P)) {I J : Finset (Fin n)}
    (hs : J ⊆ I) (hc : I.card ≤ t+1) : 0 ≤ y I ∧ y I ≤ y J ∧ y J ≤ 1 :=
  ⟨sherali_adams_coordinate_nonneg hy hc, sherali_adams_coordinate_monotone hy hs hc,
    sherali_adams_coordinate_le_one hy ((Finset.card_le_card hs).trans hc)⟩

/-- The valid conditioning range of (ii) is |I| ≤ t. The printed t+1
is refuted below, including all rows of the actual linearization. -/
theorem sherali_adams_coordinate_eq_zero_of_empty_all_one_face
    (hy : y ∈ R_{t}(P)) {I : Finset (Fin n)} (hc : I.card ≤ t)
    (hf : {x ∈ P.points | ∀ i ∈ I, x i = 1} = ∅) : y I = 0 := by
  by_contra h
  have pos := lt_of_le_of_ne (sherali_adams_coordinate_nonneg hy (I := I) (by omega)) (Ne.symm h)
  have hr := sherali_adams_condition_rows hy hc
  let x := fun i => y (insert i I) / y I
  have feasible : x ∈ P.points := by
    constructor
    · intro i
      exact ⟨div_nonneg (hr.1 i).1 pos.le, (div_le_one pos).mpr (hr.1 i).2⟩
    · intro r
      simp only [x, ← mul_div_assoc, ← Finset.sum_div, mul_one]
      exact (le_div_iff₀ pos).mpr (hr.2 r)
  have mem : x ∈ {z ∈ P.points | ∀ i ∈ I, z i = 1} :=
    ⟨feasible, fun i hi => by simp [x,Finset.insert_eq_of_mem hi,h]⟩
  rw [hf] at mem
  exact mem

namespace SheraliAdams.Counterexample

/-- The box cut by 2 x₀ + 2 x₁ ≤ 3. -/
def poly : System 2 := ⟨1, fun _ _ => -2, fun _ => -3⟩

noncomputable def point : Moment 2 := fun I =>
  if I = ∅ then 1 else if I.card = 1 then 1/2 else 1/4

lemma face_empty :
    {x ∈ poly.points | ∀ i ∈ (Finset.univ : Finset (Fin 2)), x i = 1} = ∅ := by
  apply Set.eq_empty_of_forall_notMem
  rintro x ⟨hx,h⟩
  have r := hx.2 ⟨0,by decide⟩
  change (-3 : ℝ) * 1 ≤ ∑ j, (-2 : ℝ) * x j at r
  norm_num [Fin.sum_univ_two, h 0 (Finset.mem_univ _), h 1 (Finset.mem_univ _)] at r

lemma conditioned (i : Fin 2) :
    poly.rows (point {i}) (fun j => point {j,i}) ∧
    poly.rows (point ∅ - point {i}) (fun j => point {j} - point {i,j}) := by
  unfold System.rows
  unfold poly
  dsimp only
  fin_cases i <;>
    norm_num [point, Fin.sum_univ_two, Fin.forall_fin_two,
      Finset.card_insert_of_notMem]

lemma mem : point ∈ R_{1}(poly) := by
  apply (mem_sherali_adams_relaxation_iff (by decide) (by decide)).2
  refine ⟨by simp [point], ?_⟩
  intro I J _ lo hi
  by_cases h : I.card = 0
  · have hj : J.card = 1 := by omega
    obtain ⟨j,rfl⟩ := Finset.card_eq_one.mp hj
    obtain rfl := Finset.card_eq_zero.mp h
    simpa [mass_singleton] using (conditioned j).2
  · have hi' : I.card = 1 := by omega
    obtain rfl := Finset.card_eq_zero.mp (show J.card = 0 by omega)
    obtain ⟨i,rfl⟩ := Finset.card_eq_one.mp hi'
    simpa using (conditioned i).1

/-- Failure of 10.12(ii) at degree t+1, even for t=1 with two variables. -/
theorem refute_printed_bound :
    ¬ (∀ y ∈ R_{1}(poly), ∀ I : Finset (Fin 2), I.card ≤ 1+1 →
      {x ∈ poly.points | ∀ i ∈ I, x i = 1} = ∅ → y I = 0) := by
  intro h
  have he := h point mem Finset.univ (by decide) face_empty
  norm_num [point, Finset.univ_nonempty.ne_empty] at he

end SheraliAdams.Counterexample
