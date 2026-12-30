/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import Mathlib.RingTheory.Localization.Integer
import Mathlib.RingTheory.Localization.Rat
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap05.section_5_2_5.ch5_sec5_2_5_theorem_5_19

open IsLocalization
open scoped BigOperators

section Exercise514

variable {n : ℕ}

/-- A rational number is an integer exactly when its reduced denominator is `1`. -/
theorem rat_isInteger_iff_den_eq_one (q : ℚ) : IsInteger ℤ q ↔ q.den = 1 := by
  rw [Rat.isLocalizationIsInteger_iff, Rat.den_eq_one_iff]
  constructor
  · rintro ⟨z, rfl⟩
    simp
  · intro hq
    exact ⟨q.num, hq⟩

/-- The index set of nonintegral coefficients of the rational vector `a`. -/
def nonintegralCoefficientSupport (a : Fin n → ℚ) : Finset (Fin n) :=
  let _ : DecidablePred (fun j : Fin n ↦ ¬ IsInteger ℤ (a j)) := fun j ↦ by
      simpa [rat_isInteger_iff_den_eq_one] using
        (inferInstance : Decidable ((a j).den ≠ 1))
  Finset.univ.filter (fun j ↦ ¬ IsInteger ℤ (a j))

/-- Membership in `nonintegralCoefficientSupport a` is exactly nonintegrality of the coefficient
`a j`. -/
@[simp] theorem mem_nonintegralCoefficientSupport_iff
    (a : Fin n → ℚ)
    (j : Fin n) :
    j ∈ nonintegralCoefficientSupport a ↔ ¬ IsInteger ℤ (a j) := by
  simp [nonintegralCoefficientSupport]

/-- The set `S = {x ∈ ℤ_+^n : ∑ a_j x_j = b}` from Exercise 5.14. -/
def exercise514SolutionSet (a : Fin n → ℚ) (b : ℚ) : Set (Fin n → ℤ) :=
  {x | (∀ j : Fin n, 0 ≤ x j) ∧ ∑ j, a j * (x j : ℚ) = b}

/-- The cut `∑_{j ∈ J} x_j ≥ 1` attached to the nonintegral coefficient support `J`. -/
def nonintegralCoefficientSupportCut (a : Fin n → ℚ) : Set (Fin n → ℝ) :=
  {x | 1 ≤ Finset.sum (nonintegralCoefficientSupport a) fun j ↦ x j}

/-- Membership in `nonintegralCoefficientSupportCut a` is exactly the inequality
`∑_{j ∈ J} x_j ≥ 1`. -/
theorem mem_nonintegralCoefficientSupportCut_iff
    (a : Fin n → ℚ)
    (x : Fin n → ℝ) :
    x ∈ nonintegralCoefficientSupportCut a ↔
      1 ≤ Finset.sum (nonintegralCoefficientSupport a) fun j ↦ x j :=
  Iff.rfl

/-- Helper for Exercise 5.14: if every coordinate on the nonintegral coefficient support vanishes,
then the tableau-row sum is an integer. -/
private lemma sumIsIntegerOfVanishOnNonintegralSupport
    (a : Fin n → ℚ) (x : Fin n → ℤ)
    (hvanish : ∀ j ∈ nonintegralCoefficientSupport a, x j = 0) :
    IsInteger ℤ (∑ j, a j * (x j : ℚ)) := by
  -- First show that each coordinate contribution is integral, either because the coefficient is
  -- integral or because the corresponding variable vanishes on the support.
  have hterm : ∀ j : Fin n, IsInteger ℤ (a j * (x j : ℚ)) := by
    intro j
    by_cases hj : j ∈ nonintegralCoefficientSupport a
    · simpa [hvanish j hj] using (IsLocalization.isInteger_zero : IsInteger ℤ (0 : ℚ))
    · have haj_integer : IsInteger ℤ (a j) := by
        simpa using hj
      have hxj_integer : IsInteger ℤ ((x j : ℚ)) := by
        change ((x j : ℚ)) ∈ (algebraMap ℤ ℚ).rangeS
        exact RingHom.mem_rangeS_self (algebraMap ℤ ℚ) (x j)
      exact IsLocalization.isInteger_mul haj_integer hxj_integer
  -- Build the full sum from the coordinatewise integral contributions.
  have hsum :
      ∀ s : Finset (Fin n), IsInteger ℤ (Finset.sum s fun j ↦ a j * (x j : ℚ)) := by
    intro s
    refine Finset.induction_on s ?_ ?_
    · simpa using (IsLocalization.isInteger_zero : IsInteger ℤ (0 : ℚ))
    · intro j s hj hs
      simpa [Finset.sum_insert hj] using IsLocalization.isInteger_add (hterm j) hs
  simpa using hsum Finset.univ

/-- Helper for Exercise 5.14: every solution with nonintegral right-hand side uses some variable
whose coefficient is nonintegral. -/
private lemma exists_nonintegralSupport_index_of_mem_solutionSet
    (a : Fin n → ℚ) {b : ℚ} {x : Fin n → ℤ}
    (hx : x ∈ exercise514SolutionSet a b)
    (hb_nonintegral : ¬ IsInteger ℤ b) :
    ∃ j, j ∈ nonintegralCoefficientSupport a ∧ x j ≠ 0 := by
  rcases hx with ⟨_, hx_sum⟩
  -- If every support coordinate vanished, the tableau row would force `b` to be integral.
  by_contra hno
  have hvanish : ∀ j ∈ nonintegralCoefficientSupport a, x j = 0 := by
    intro j hj
    by_contra hxj_ne
    exact hno ⟨j, hj, hxj_ne⟩
  have hsum_integer : IsInteger ℤ (∑ j, a j * (x j : ℚ)) :=
    sumIsIntegerOfVanishOnNonintegralSupport a x hvanish
  have hb_integer : IsInteger ℤ b := by
    simpa [hx_sum] using hsum_integer
  exact hb_nonintegral hb_integer

/-- Exercise 5.14 (1). If `b` is positive and nonintegral, then every point of
`S = {x ∈ ℤ_+^n : ∑ a_j x_j = b}` satisfies the valid inequality
`∑_{j ∈ J} x_j ≥ 1`, where `J = {j : a_j ∉ ℤ}`. -/
theorem exercise_5_14_nonintegral_support_cut_valid
    (a : Fin n → ℚ)
    {b : ℚ}
    (hb_pos : 0 < b)
    (hb_nonintegral : ¬ IsInteger ℤ b) :
    ∀ ⦃x : Fin n → ℤ⦄, x ∈ exercise514SolutionSet a b →
      (fun j ↦ (x j : ℝ)) ∈ nonintegralCoefficientSupportCut a := by
  -- Keep the source-side positivity hypothesis in scope; the witness extraction route only uses
  -- the nonintegrality conclusion.
  have _ : b ≠ 0 := ne_of_gt hb_pos
  intro x hx
  rcases hx with ⟨hx_nonneg, hx_sum⟩
  -- Route correction: extract one nonzero variable on the nonintegral support, then lower-bound
  -- the support sum by that single coordinate.
  obtain ⟨j, hj_support, hxj_ne_zero⟩ :=
    exists_nonintegralSupport_index_of_mem_solutionSet a ⟨hx_nonneg, hx_sum⟩ hb_nonintegral
  rw [mem_nonintegralCoefficientSupportCut_iff]
  -- The chosen integer coordinate is nonnegative and nonzero, hence at least `1`.
  have hxj_pos : 0 < x j := lt_of_le_of_ne (hx_nonneg j) (Ne.symm hxj_ne_zero)
  have hxj_one_le : (1 : ℤ) ≤ x j := by
    simpa using (Int.add_one_le_iff.mpr hxj_pos)
  have hxj_one_le_real : (1 : ℝ) ≤ (x j : ℝ) := by
    exact_mod_cast hxj_one_le
  have hsupport_nonneg :
      ∀ i ∈ nonintegralCoefficientSupport a, 0 ≤ (x i : ℝ) := by
    intro i hi
    exact_mod_cast hx_nonneg i
  -- A single positive term already forces the whole support sum to be at least `1`.
  calc
    1 ≤ (x j : ℝ) := hxj_one_le_real
    _ ≤ Finset.sum (nonintegralCoefficientSupport a) fun i ↦ (x i : ℝ) := by
      exact Finset.single_le_sum hsupport_nonneg hj_support

/-- A stage-indexed lexicographic cutting-plane run for a bounded pure integer program whose
nonterminal step adjoins the support cut from Exercise 5.14 (1) coming from the selected tableau
row. The row right-hand side is retained explicitly because the support cut is source-faithful
only for positive nonintegral right-hand sides. -/
structure NonintegralCoefficientSupportLexicographicCuttingPlaneMethod (n : ℕ) where
  feasibleRegion : Set (Fin (n + 1) → ℝ)
  bounded_feasibleRegion : Bornology.IsBounded feasibleRegion
  relaxation : ℕ → Set (Fin n → ℝ)
  iterates : ℕ → Fin (n + 1) → ℝ
  iterates_mem_feasibleRegion : ∀ t : ℕ, iterates t ∈ feasibleRegion
  iterates_mem_relaxation : ∀ t : ℕ, (fun j ↦ iterates t j.succ) ∈ relaxation t
  selectedRow : ℕ → Option (Fin (n + 1))
  selectedRow_none_iff :
    ∀ t : ℕ, selectedRow t = none ↔
      ∀ k : Fin (n + 1), iterates t k ∈ Set.range (Int.cast : ℤ → ℝ)
  cutCoeff : ℕ → Fin n → ℚ
  cutRhs : ℕ → ℚ
  selectedRow_cutRhs_pos :
    ∀ ⦃t : ℕ⦄ ⦃k : Fin (n + 1)⦄, selectedRow t = some k → 0 < cutRhs t
  selectedRow_cutRhs_nonintegral :
    ∀ ⦃t : ℕ⦄ ⦃k : Fin (n + 1)⦄, selectedRow t = some k → ¬ IsInteger ℤ (cutRhs t)
  relaxation_step :
    ∀ ⦃t : ℕ⦄ ⦃k : Fin (n + 1)⦄, selectedRow t = some k →
      relaxation (t + 1) =
        relaxation t ∩ nonintegralCoefficientSupportCut (cutCoeff t)
  lexicographically_nonincreasing :
    ∀ t : ℕ, toLex (iterates (t + 1)) ≤ toLex (iterates t)
  selectedRow_spec :
    ∀ ⦃t : ℕ⦄ ⦃k : Fin (n + 1)⦄, selectedRow t = some k →
      (∀ i : Fin (n + 1), i < k → iterates t i ∈ Set.range (Int.cast : ℤ → ℝ)) ∧
        iterates t k ∉ Set.range (Int.cast : ℤ → ℝ)
  /-- The nonbasic columns of the current tableau. The coefficient vector on
  these columns is extended by zero (or by integral basic coefficients). -/
  nonbasic : ℕ → Finset (Fin n)
  basicSolution : ∀ t j, j ∈ nonbasic t → iterates t j.succ = 0
  basicCoeff : ∀ t j, j ∉ nonbasic t → IsInteger ℤ (cutCoeff t j)

namespace NonintegralCoefficientSupportLexicographicCuttingPlaneMethod

/-- A support-cut lexicographic run stops at stage `t` when no tableau row is selected for the
next support cut. -/
def StopsAt
    {n : ℕ} (A : NonintegralCoefficientSupportLexicographicCuttingPlaneMethod n) (t : ℕ) : Prop :=
  A.selectedRow t = none

/-- An active support inequality separates the current basic solution. -/
theorem separated (A : NonintegralCoefficientSupportLexicographicCuttingPlaneMethod n)
    (t : ℕ) :
    (fun j ↦ A.iterates t j.succ) ∉ nonintegralCoefficientSupportCut (A.cutCoeff t) := by
  intro h
  rw [mem_nonintegralCoefficientSupportCut_iff, Finset.sum_eq_zero] at h
  · norm_num at h
  intro j hj
  exact A.basicSolution t j (by
    by_contra h
    exact (mem_nonintegralCoefficientSupport_iff _ _).mp hj (A.basicCoeff t j h))

end NonintegralCoefficientSupportLexicographicCuttingPlaneMethod

/-- Exercise 5.14 (2), for the fixed-column formulation. Earlier cuts remain
in force. A repeated support would both contain and separate the current
basic solution, so at most the number of subsets of the columns can occur. -/
theorem nonintegral_coefficient_support_lexicographic_cutting_plane_method_terminates
    (A : NonintegralCoefficientSupportLexicographicCuttingPlaneMethod n) :
    ∃ T : ℕ, A.StopsAt T := by
  by_contra! h
  have step (t : ℕ) : A.relaxation (t+1) =
      A.relaxation t ∩ nonintegralCoefficientSupportCut (A.cutCoeff t) := by
    cases e : A.selectedRow t with
    | none => exact False.elim (h t e)
    | some k => exact A.relaxation_step e
  have mono : Antitone A.relaxation := antitone_nat_of_succ_le fun t => by
    rw [step]; exact Set.inter_subset_left
  let J := fun t => nonintegralCoefficientSupport (A.cutCoeff t)
  have diff {i j : ℕ} (lt : i < j) : J i ≠ J j := by
    intro eq
    have mem := mono (show i+1 ≤ j from lt) (A.iterates_mem_relaxation j)
    rw [step] at mem
    apply A.separated j
    change 1 ≤ ∑ k ∈ J j, A.iterates j k.succ
    rw [← eq]
    exact mem.2
  have inj : Function.Injective J := by
    intro i j e
    exact le_antisymm (le_of_not_gt fun l => diff l e.symm) (le_of_not_gt fun l => diff l e)
  haveI : Finite ℕ := Finite.of_injective J inj
  exact not_finite ℕ

end Exercise514

/-- The old floor premise already fails for max x with 4x+y=3. The
support cut moves the optimum from 3/4 to 1/2, still strictly above zero. -/
theorem exercise_5_14_floor_premise_counterexample :
    let P := {x : ℝ | ∃ y : ℝ, 0 ≤ x ∧ 0 ≤ y ∧ 4*x+y = 3}
    let Q := {x : ℝ | ∃ y : ℝ, 0 ≤ x ∧ 0 ≤ y ∧ 4*x+y = 3 ∧
      ![x,y] ∈ nonintegralCoefficientSupportCut ![1,1/4]}
    IsGreatest P (3/4) ∧ IsGreatest Q (1/2) ∧ (⌊(3/4 : ℝ)⌋ : ℝ) < 1/2 := by
  have support : nonintegralCoefficientSupport ![(1 : ℚ),1/4] = {1} := by
    ext j
    rw [mem_nonintegralCoefficientSupport_iff,rat_isInteger_iff_den_eq_one]
    fin_cases j <;> decide +kernel
  refine ⟨⟨⟨0,by norm_num⟩,?_⟩,⟨⟨1,by norm_num [mem_nonintegralCoefficientSupportCut_iff,support]⟩,
    ?_⟩,by norm_num⟩
  · rintro x ⟨y,_,h,e⟩
    linarith
  · rintro x ⟨y,_,_,e,h⟩
    rw [mem_nonintegralCoefficientSupportCut_iff,support,Finset.sum_singleton] at h
    change 1 ≤ y at h
    linarith

/-!
## Exercise 5.14 (2), with the growing tableau of (5.27)

There is an infinite run. Maximize x₁ over nonnegative integers with
2x₂ + x₃ + x₄ = 2 and 6x₁ + 3x₅ = x₃ + 2x₄. Write x₀ = x₁.
At round k the two successive slack columns are dₖ and rₖ₊₁.
The active side alternates between columns 3 and 4. Column r₀ is x₅.
Only the prefix ending at `last k odd` belongs to a stage. Values beyond
this index are ignored and need not be nonnegative.
-/
namespace Support514
noncomputable section

abbrev Point := ℕ → ℝ
def r (k : ℕ) := 5 + 2*k
def d (k : ℕ) := 6 + 2*k
def side (k : ℕ) := if k%2 = 0 then 3 else 4
def last (k : ℕ) (odd : Bool) := if odd then d k else r k
def mid (k : ℕ) (odd : Bool) := if odd then r k else side k
def scale (k : ℕ) : ℝ := 2^(k+1)

lemma side_cases (k : ℕ) : (side k = 3 ∧ side (k+1) = 4) ∨
    (side k = 4 ∧ side (k+1) = 3) := by unfold side; split_ifs <;> omega

lemma side_period (k : ℕ) : side (k+2) = side k := by unfold side; split_ifs <;> omega
lemma scale_succ (k : ℕ) : scale (k+1) = scale k * 2 := pow_succ _ _
lemma scale_ge (k : ℕ) : 2 ≤ scale k := by
  induction k with
  | zero => norm_num [scale]
  | succ k ih => rw [scale_succ]; linarith

lemma scale_mono : Monotone scale := monotone_nat_of_le_succ fun k => by
  rw [scale_succ]; linarith [scale_ge k]

/-- Equations alone. All three nonbasic inputs will be free over ℝ. -/
def original (x : Point) : Prop :=
  x 0 = x 1 ∧ 2*x 2 + x 3 + x 4 = 2 ∧ 6*x 1 + 3*x 5 = x 3 + 2*x 4

def firstCut (k : ℕ) (x : Point) : Prop :=
  x (d k) + 1 = x 2 + x (side k) + x (r k)

def secondCut (k : ℕ) (x : Point) : Prop :=
  x (r (k+1)) + 1 = x 2 + x (r k) + x (d k)

def equations (k : ℕ) (odd : Bool) (x : Point) : Prop :=
  original x ∧ (∀ i < k, firstCut i x ∧ secondCut i x) ∧ (odd = true → firstCut k x)

def feasible (k : ℕ) (odd : Bool) (x : Point) : Prop :=
  equations k odd x ∧ ∀ j ≤ last k odd, 0 ≤ x j

theorem append_first (k : ℕ) (x : Point) :
    equations k true x ↔ equations k false x ∧ firstCut k x := by
  simp [equations,and_assoc]

theorem append_second (k : ℕ) (x : Point) :
    equations (k+1) false x ↔ equations k true x ∧ secondCut k x := by
  constructor
  · intro h
    exact ⟨⟨h.1,fun i hi => h.2.1 i (by omega),fun _ => (h.2.1 k (by omega)).1⟩,
      (h.2.1 k (by omega)).2⟩
  · rintro ⟨h,g⟩
    refine ⟨h.1,?_,by simp⟩
    intro i hi
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with l|rfl
    · exact h.2.1 i l
    exact ⟨h.2.2 rfl,g⟩

lemma balance {x : Point} (h : original x) (k : ℕ) :
    2*x 2 + x (side k) + x (side (k+1)) = 2 := by
  rcases side_cases k with ⟨a,b⟩|⟨a,b⟩ <;> rw [a,b] <;> linarith [h.2.1]

variable {k : ℕ} {o : Bool} {x : Point}

/-- Closed form of every old row, by elimination from the actual slack equations. -/
lemma r_value (h : equations k o x) (i : ℕ) (hi : i ≤ k) :
    x (r i) = (x (side i) + 2*x (side (i+1)))/3 - scale i*x 1 := by
  induction i with
  | zero =>
    change x 5 = (x 3 + 2*x 4)/3 - (2:ℝ)^(0+1)*x 1
    linarith [h.1.2.2]
  | succ i ih =>
    obtain ⟨a,b⟩ := h.2.1 i hi
    unfold firstCut at a
    unfold secondCut at b
    rw [side_period,scale_succ]
    linarith [balance h.1 i,ih (by omega)]

lemma d_value (h : equations k o x) (i : ℕ) (hi : i < k ∨ (i = k ∧ o = true)) :
    x (d i) = (5*x (side i) + x (side (i+1)))/6 - scale i*x 1 := by
  have cut : firstCut i x := by
    rcases hi with a|⟨rfl,b⟩
    · exact (h.2.1 _ a).1
    exact h.2.2 b
  unfold firstCut at cut
  linarith [balance h.1 i,r_value h i (by omega)]

lemma index_cases {j : ℕ} (hj : j ≤ last k o) :
    j ≤ 4 ∨ (∃ i ≤ k, j = r i) ∨ ∃ i, (i < k ∨ i = k ∧ o = true) ∧ j = d i := by
  by_cases e : j ≤ 4
  · exact Or.inl e
  right
  by_cases p : j%2 = 1
  · left; refine ⟨(j-5)/2,?_⟩
    cases o <;> simp [last,r,d] at * <;> omega
  right
  refine ⟨(j-6)/2,?_⟩
  cases o <;> simp [last,r,d] at * <;> omega

/-- A simultaneous solution of all the equalities, with input z, u and a
function assigning the two side values. -/
def pack (z u : ℝ) (a : ℕ → ℝ) (j : ℕ) : ℝ :=
  if j ≤ 1 then z else if j = 2 then u else if j ≤ 4 then a j else
  let i := (j-5)/2
  if j%2 = 1 then (a (side i) + 2*a (side (i+1)))/3 - scale i*z
  else (5*a (side i) + a (side (i+1)))/6 - scale i*z

@[simp] lemma pack_side (z u : ℝ) (a : ℕ → ℝ) (i : ℕ) :
    pack z u a (side i) = a (side i) := by
  rcases side_cases i with ⟨e,_⟩|⟨e,_⟩ <;> rw [e] <;> rfl
@[simp] lemma pack_r (z u : ℝ) (a : ℕ → ℝ) (i : ℕ) :
    pack z u a (r i) = (a (side i) + 2*a (side (i+1)))/3 - scale i*z := by
  unfold pack
  rw [if_neg (show ¬ r i ≤ 1 by unfold r; omega),if_neg (show r i ≠ 2 by unfold r; omega),
    if_neg (show ¬ r i ≤ 4 by unfold r; omega),show (r i-5)/2 = i by unfold r; omega,
    if_pos (show r i%2 = 1 by unfold r; omega)]
@[simp] lemma pack_d (z u : ℝ) (a : ℕ → ℝ) (i : ℕ) :
    pack z u a (d i) = (5*a (side i) + a (side (i+1)))/6 - scale i*z := by
  unfold pack
  rw [if_neg (show ¬ d i ≤ 1 by unfold d; omega),if_neg (show d i ≠ 2 by unfold d; omega),
    if_neg (show ¬ d i ≤ 4 by unfold d; omega),show (d i-5)/2 = i by unfold d; omega,
    if_neg (show d i%2 ≠ 1 by unfold d; omega)]

lemma pack_eqns (z u : ℝ) (a : ℕ → ℝ) (ha : 2*u + a 3 + a 4 = 2) :
    equations k o (pack z u a) := by
  have bal (i) : 2*u + a (side i) + a (side (i+1)) = 2 := by
    rcases side_cases i with ⟨e,f⟩|⟨e,f⟩ <;> rw [e,f] <;> linarith
  have e (i) : firstCut i (pack z u a) ∧ secondCut i (pack z u a) := by
    simp only [firstCut,secondCut,pack_side,pack_r,pack_d,side_period,scale_succ,
      show pack z u a 2 = u from rfl]
    constructor <;> linarith [bal i]
  refine ⟨⟨rfl,ha,?_⟩,fun i _ => e i,fun _ => (e k).1⟩
  change 6*z + 3*pack z u a (r 0) = a 3 + 2*a 4
  rw [pack_r]
  norm_num [scale,side]
  ring

/-- Objective row after the elimination in (5.28). -/
def numer (o : Bool) (u b c : ℝ) :=
  if o then 3 - 3*u - 2*b - c else 4 - 4*u - b - 3*c

lemma objective_row (h : equations k o x) :
    (3 * scale k) * x 0 = numer o (x 2) (x (mid k o)) (x (last k o)) := by
  have e := r_value h k le_rfl
  rw [h.1.1]
  cases o
  · simp [mid,last,numer]
    linarith [balance h.1 k]
  · simp [mid,last,numer]
    linarith [balance h.1 k,d_value h k (Or.inr ⟨rfl,rfl⟩)]

def near (o : Bool) (u b c : ℝ) := if o then 1-u+c-b else b
def sides (k : ℕ) (u w : ℝ) (i : ℕ) := if i = side k then w else 2-2*u-w

/-- Inverse of the coordinate projection to the three proposed nonbasic
columns. It works for unrestricted values, not just the basic solution. -/
def solve (k : ℕ) (o : Bool) (u b c : ℝ) : Point :=
  pack (numer o u b c / (3 * scale k)) u (sides k u (near o u b c))

lemma solve_spec (k : ℕ) (o : Bool) (u b c : ℝ) :
    equations k o (solve k o u b c) ∧ solve k o u b c 2 = u ∧
    solve k o u b c (mid k o) = b ∧ solve k o u b c (last k o) = c := by
  have bal : 2*u + sides k u (near o u b c) 3 + sides k u (near o u b c) 4 = 2 := by
    rcases side_cases k with ⟨e,_⟩|⟨e,_⟩ <;> simp [sides,e]
    ring
  have diff : side (k+1) ≠ side k := by rcases side_cases k with h|h <;> omega
  have pos : 0 < scale k := by linarith [scale_ge k]
  refine ⟨pack_eqns _ _ _ bal,rfl,?_⟩
  cases o <;> simp [solve,mid,last,pack_side,pack_r,pack_d,near,numer,sides,diff] <;>
    (try constructor) <;> field_simp <;> ring

lemma unique_on_prefix {y : Point} (h : equations k o x) (g : equations k o y)
    (u : x 2 = y 2) (b : x (mid k o) = y (mid k o)) (c : x (last k o) = y (last k o)) :
    ∀ j ≤ last k o, x j = y j := by
  have z : x 0 = y 0 := by
    apply mul_left_cancel₀ (show 3 * scale k ≠ 0 by linarith [scale_ge k])
    rw [objective_row h,objective_row g,u,b,c]
  have x1 : x 1 = y 1 := by rw [← h.1.1,← g.1.1,z]
  have w : x (side k) = y (side k) := by
    cases o
    · exact b
    · have hx := h.2.2 rfl
      have hy := g.2.2 rfl
      unfold firstCut at hx hy
      simp only [mid,last,if_true] at b c
      linarith
  have eq : x 3 = y 3 ∧ x 4 = y 4 := by
    rcases side_cases k with ⟨e,_⟩|⟨e,_⟩ <;> rw [e] at w <;>
      constructor <;> linarith [h.1.2.1,g.1.2.1]
  have s (i) : x (side i) = y (side i) := by
    rcases side_cases i with ⟨e,_⟩|⟨e,_⟩ <;> rw [e]
    · exact eq.1
    exact eq.2
  intro j hj
  rcases index_cases hj with low|⟨i,hi,rfl⟩|⟨i,hi,rfl⟩
  · rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 by omega) with
      rfl|rfl|rfl|rfl|rfl
    · exact z
    · exact x1
    · exact u
    · exact eq.1
    exact eq.2
  · rw [r_value h i hi,r_value g i hi,s i,s (i+1),x1]
  · rw [d_value h i hi,d_value g i hi,s i,s (i+1),x1]

/-- The complement of the proposed basis in columns 1,...,5+t. -/
def columns (k : ℕ) (o : Bool) : Finset ℕ := {2,mid k o,last k o}

lemma positions (k : ℕ) (o : Bool) : 2 < mid k o ∧ mid k o < last k o := by
  cases o <;> simp [mid,last,r,d,side] <;> (try split_ifs) <;> omega

lemma card_columns (k : ℕ) (o : Bool) : (columns k o).card = 3 := by
  obtain ⟨a,b⟩ := positions k o
  simp [columns,a.ne,b.ne,(a.trans b).ne]

def basis (k : ℕ) (o : Bool) := Finset.Icc 1 (last k o) \ columns k o

theorem basis_size (k : ℕ) (o : Bool) :
    (basis k o).card = 2 + (2*k + o.toNat) := by
  obtain ⟨a,b⟩ := positions k o
  have h : columns k o ⊆ Finset.Icc 1 (last k o) := by
    intro j hj
    simp [columns] at hj
    rw [Finset.mem_Icc]
    omega
  rw [basis,Finset.card_sdiff_of_subset h,card_columns,Nat.card_Icc]
  cases o <;> simp [last,d,r] <;> omega

/-- A genuine basis of the (2+t)-row system. For each nonbasic assignment,
there exists exactly one assignment of all (5+t) columns and the objective.
The witness is explicit, including at degenerate vertices. -/
theorem basis_inverse (k : ℕ) (o : Bool) (u b c : ℝ) :
    ∃! y : Fin (last k o + 1) → ℝ, ∃ x : Point, equations k o x ∧
      x 2 = u ∧ x (mid k o) = b ∧ x (last k o) = c ∧ ∀ j, y j = x j.val := by
  obtain ⟨h,h1,h2,h3⟩ := solve_spec k o u b c
  refine ⟨fun j => solve k o u b c j.val,⟨_,h,h1,h2,h3,fun _ => rfl⟩,?_⟩
  rintro y ⟨x,g,g1,g2,g3,ey⟩
  funext j
  exact (ey j).trans (unique_on_prefix g h (g1.trans h1.symm) (g2.trans h2.symm)
    (g3.trans h3.symm) _ (Nat.le_of_lt_succ j.isLt))

def vertex (k : ℕ) (o : Bool) := solve k o 0 0 0

lemma basic (k : ℕ) (o : Bool) : equations k o (vertex k o) ∧
    vertex k o 2 = 0 ∧ vertex k o (mid k o) = 0 ∧ vertex k o (last k o) = 0 :=
  solve_spec _ _ _ _ _

lemma objective_value (k : ℕ) (o : Bool) :
    3 * scale k * vertex k o 0 = if o then 3 else 4 := by
  obtain ⟨e,a,b,c⟩ := basic k o
  rw [objective_row e,a,b,c]; simp [numer]

lemma objective_bounds (k : ℕ) (o : Bool) :
    0 < vertex k o 0 ∧ vertex k o 0 < 1 := by
  have h := objective_value k o
  have s := scale_ge k
  have p : 0 < 3 * scale k := by linarith
  constructor
  · exact pos_of_mul_pos_right (by split_ifs at h <;> linarith : 0 < 3*scale k*vertex k o 0) p.le
  exact (mul_lt_mul_iff_right₀ p).mp (by split_ifs at h <;> linarith)

lemma values_at_sides (k : ℕ) (o : Bool) :
    vertex k o (side k) = (if o then 1 else 0) ∧
    vertex k o (side (k+1)) = (if o then 1 else 2) := by
  have diff : side (k+1) ≠ side k := by rcases side_cases k with h|h <;> omega
  cases o <;> norm_num [vertex,solve,near,pack_side,sides,diff]

/-- All earlier slack rows remain feasible. An old r-column is bounded
using the factor two between consecutive scales. For d-columns the
penultimate index needs the opposite side, and older indices use four. -/
theorem feasible_vertex (k : ℕ) (o : Bool) : feasible k o (vertex k o) := by
  let x := vertex k o
  obtain ⟨h,u,m,l⟩ := basic k o
  obtain ⟨w,v⟩ := values_at_sides k o
  have pos : 0 < x 1 := by unfold x; rw [← h.1.1]; exact (objective_bounds k o).1
  have val : 3 * scale k * x 1 ≤ 4 := by
    unfold x; rw [← h.1.1,objective_value]; split <;> norm_num
  have both : 0 ≤ x 3 ∧ 0 ≤ x 4 := by
    change 0 ≤ vertex k o 3 ∧ 0 ≤ vertex k o 4
    rcases side_cases k with ⟨a,b⟩|⟨a,b⟩ <;> rw [a] at w <;> rw [b] at v <;>
      cases o <;> norm_num at w v <;> constructor <;> linarith
  have nn (i : ℕ) : 0 ≤ x (side i) := by
    rcases side_cases i with ⟨a,_⟩|⟨a,_⟩ <;> rw [a]
    · exact both.1
    exact both.2
  have sum (i) : x (side i) + x (side (i+1)) = 2 := by
    simpa only [x,u,mul_zero,zero_add] using balance h.1 i
  have prev (i) (hi : i < k) : 3 * scale i * x 1 ≤ 2 := by
    have e := mul_le_mul_of_nonneg_right (scale_mono (show i+1 ≤ k from hi)) pos.le
    rw [scale_succ] at e
    linarith
  refine ⟨h,?_⟩
  intro j hj
  change 0 ≤ x j
  rcases index_cases hj with low|⟨i,hi,rfl⟩|⟨i,hi,rfl⟩
  · rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 by omega) with
      rfl|rfl|rfl|rfl|rfl
    · exact (objective_bounds k o).1.le
    · exact pos.le
    · exact u.ge
    · exact both.1
    exact both.2
  · rcases hi.eq_or_lt with rfl|lt
    · cases o
      · exact l.ge
      exact m.ge
    unfold x; rw [r_value h i lt.le]
    change 0 ≤ (x (side i) + 2*x (side (i+1)))/3 - scale i*x 1
    linarith [sum i,nn (i+1),prev i lt]
  · rcases hi with lt|⟨rfl,rfl⟩
    · unfold x; rw [d_value h i (Or.inl lt)]
      change 0 ≤ (5*x (side i) + x (side (i+1)))/6 - scale i*x 1
      rcases Nat.lt_or_eq_of_le (show i+1 ≤ k from lt) with old|e
      · have a := prev (i+1) old
        rw [scale_succ] at a
        linarith [sum i,nn i]
      · have big : 1 ≤ x (side i) := by
          rw [← side_period i,show i+2 = k+1 by omega]
          change 1 ≤ vertex k o (side (k+1))
          rw [v]; split <;> norm_num
        linarith [prev i lt,nn (i+1)]
    exact l.ge

/-- The coefficients of (5.28) in the order x₀, x₂, x_mid, x_last.
Every other basic column has coefficient zero in this row. -/
def denom (k : ℕ) : ℚ := 3 * 2^(k+1)
def cost (k : ℕ) (o : Bool) : Fin 4 → ℚ :=
  ![1,(if o then 3 else 4)/denom k,(if o then 2 else 1)/denom k,
     (if o then 1 else 3)/denom k]
def rhs (k : ℕ) (o : Bool) : ℚ := (if o then 3 else 4)/denom k
def indices (k : ℕ) (o : Bool) : Fin 4 → ℕ := ![0,2,mid k o,last k o]

theorem row_identity (h : equations k o x) :
    ∑ i : Fin 4, (cost k o i : ℝ) * x (indices k o i) = (rhs k o : ℝ) := by
  have e := objective_row h
  have s : 0 < scale k := by linarith [scale_ge k]
  have cast : (denom k : ℝ) = 3*scale k := by simp [denom,scale]
  cases o <;> simp [cost,rhs,indices,Fin.sum_univ_succ,cast,numer] at e ⊢ <;>
    field_simp <;> linarith

lemma cost_bounds (k : ℕ) (o : Bool) (i : Fin 4) (hi : i ≠ 0) :
    0 < cost k o i ∧ cost k o i < 1 := by
  have low : (6 : ℚ) ≤ denom k := by
    have s : (2 : ℚ) ≤ 2^(k+1) := by exact_mod_cast (show (2:ℝ) ≤ 2^(k+1) from scale_ge k)
    unfold denom
    linarith
  have pos : 0 < denom k := by linarith
  have b (v : ℚ) (a : 0 < v) (c : v < 6) : 0 < v/denom k ∧ v/denom k < 1 :=
    ⟨div_pos a pos,(div_lt_one pos).mpr (by linarith)⟩
  fin_cases i
  · exact (hi rfl).elim
  · change 0 < (if o then 3 else 4)/denom k ∧ (if o then 3 else 4)/denom k < 1
    apply b <;> split <;> norm_num
  · change 0 < (if o then 2 else 1)/denom k ∧ (if o then 2 else 1)/denom k < 1
    apply b <;> split <;> norm_num
  · change 0 < (if o then 1 else 3)/denom k ∧ (if o then 1 else 3)/denom k < 1
    apply b <;> split <;> norm_num

lemma fractional {q : ℚ} (h : 0 < q ∧ q < 1) : ¬ IsInteger ℤ q := by
  rw [Rat.isLocalizationIsInteger_iff]
  rintro ⟨z,rfl⟩
  have a : 0 < z := by exact_mod_cast h.1
  have b : z < 1 := by exact_mod_cast h.2
  omega

lemma support (k : ℕ) (o : Bool) :
    nonintegralCoefficientSupport (cost k o) = {1,2,3} := by
  ext i
  rw [mem_nonintegralCoefficientSupport_iff]
  by_cases hi : i = 0
  · subst i
    simp [cost,rat_isInteger_iff_den_eq_one]
  · have b := fractional (cost_bounds k o i hi)
    exact iff_of_true b (by fin_cases i <;> simp_all)

lemma cut_sum (k : ℕ) (o : Bool) (x : Point) :
    ∑ i ∈ nonintegralCoefficientSupport (cost k o), x (indices k o i) =
      x 2 + x (mid k o) + x (last k o) := by
  rw [support]
  simp [indices,add_assoc]

/-- Direct use of the validity theorem from part (1) on the objective
tableau row, including the two most recent slack columns on odd steps. -/
theorem cut_valid (k : ℕ) (o : Bool) (v : Fin 4 → ℤ)
    (hv : v ∈ exercise514SolutionSet (cost k o) (rhs k o)) :
    (fun j => (v j : ℝ)) ∈ nonintegralCoefficientSupportCut (cost k o) := by
  have b : 0 < rhs k o ∧ rhs k o < 1 := cost_bounds k o 1 (by decide)
  exact exercise_5_14_nonintegral_support_cut_valid _ b.1 (fractional b) hv

lemma rhs_eq (k : ℕ) (o : Bool) : (rhs k o : ℝ) = vertex k o 0 := by
  have e := row_identity (basic k o).1
  obtain ⟨_,u,m,l⟩ := basic k o
  rw [← e]
  simp [Fin.sum_univ_succ,indices,u,m,l,cost]

/-- All three nonbasic columns have their first nonzero entry in row 0,
where it is positive. This checks the lexicographic basis rule of p. 214. -/
theorem lex_basis (k : ℕ) (o : Bool) :
    ∀ j ∈ columns k o, ∃ i : Fin 4, indices k o i = j ∧
      0 < j ∧ 0 < cost k o i ∧ cost k o i < 1 := by
  obtain ⟨a,b⟩ := positions k o
  intro j hj
  simp [columns] at hj
  rcases hj with rfl|rfl|rfl
  · exact ⟨1,rfl,by decide,cost_bounds k o 1 (by decide)⟩
  · exact ⟨2,rfl,by omega,cost_bounds k o 2 (by decide)⟩
  exact ⟨3,rfl,by omega,cost_bounds k o 3 (by decide)⟩

/-- In fact the objective alone singles out the vertex. -/
theorem unique_optimum (h : feasible k o x) :
    x 0 < vertex k o 0 ∨ ∀ j ≤ last k o, x j = vertex k o j := by
  obtain ⟨a,b⟩ := positions k o
  obtain ⟨e,u,m,l⟩ := basic k o
  have nn := h.2 2 (by omega)
  have nm := h.2 (mid k o) b.le
  have nl := h.2 (last k o) le_rfl
  by_cases z : x 2 = 0 ∧ x (mid k o) = 0 ∧ x (last k o) = 0
  · exact Or.inr (unique_on_prefix h.1 e (z.1.trans u.symm)
      (z.2.1.trans m.symm) (z.2.2.trans l.symm))
  left
  have sep : 0 < x 2 + x (mid k o) + x (last k o) := by
    by_contra! hzero
    exact z ⟨by linarith,by linarith,by linarith⟩
  apply (mul_lt_mul_iff_right₀ (show 0 < 3 * scale k by linarith [scale_ge k])).mp
  rw [objective_row h.1,objective_value]
  unfold numer
  split <;> linarith

theorem first_fractional (k : ℕ) (o : Bool) :
    vertex k o 0 ∉ Set.range (Int.cast : ℤ → ℝ) ∧
      vertex k o 1 ∉ Set.range (Int.cast : ℤ → ℝ) := by
  have e := (basic k o).1.1.1
  rw [← e,and_self]
  obtain ⟨p,b⟩ := objective_bounds k o
  rintro ⟨n,hn⟩
  rw [← hn] at p b
  have x : 0 < n := by exact_mod_cast p
  have y : n < 1 := by exact_mod_cast b
  omega

/-- Alternate the two rows, introducing exactly one fresh column per step. -/
def advance : ℕ × Bool → ℕ × Bool
  | (k,false) => (k,true)
  | (k,true) => (k+1,false)
def phase : ℕ → ℕ × Bool
  | 0 => (0,false)
  | t+1 => advance (phase t)
abbrev roundNo (t : ℕ) := (phase t).1
abbrev oddStep (t : ℕ) := (phase t).2
abbrev width (t : ℕ) := last (roundNo t) (oddStep t)
abbrev middle (t : ℕ) := mid (roundNo t) (oddStep t)
abbrev rows (t : ℕ) := equations (roundNo t) (oddStep t)
abbrev lp (t : ℕ) := feasible (roundNo t) (oddStep t)
abbrev opt (t : ℕ) := vertex (roundNo t) (oddStep t)
abbrev B (t : ℕ) := basis (roundNo t) (oddStep t)
abbrev N (t : ℕ) := columns (roundNo t) (oddStep t)
abbrev a (t : ℕ) := cost (roundNo t) (oddStep t)
abbrev idx (t : ℕ) := indices (roundNo t) (oddStep t)

lemma phase_count (t : ℕ) : 2 * roundNo t + (oddStep t).toNat = t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    unfold roundNo oddStep at *
    rw [phase]
    rcases e : phase t with ⟨k,_|_⟩ <;> rw [e] at ih <;> simp [advance] at ih ⊢ <;> omega

theorem width_eq (t : ℕ) : width t = 5 + t := by
  have h := phase_count t
  unfold width last
  cases e : oddStep t <;> rw [e] at h <;> simp [r,d] at h ⊢ <;> omega

lemma row_step (t : ℕ) (x : Point) :
    rows (t+1) x ↔ rows t x ∧ x (width t+1) + 1 = x 2 + x (middle t) + x (width t) := by
  unfold rows width middle roundNo oddStep
  rw [phase]
  rcases e : phase t with ⟨k,_|_⟩
  · simp only [advance,append_first,firstCut,mid,last,Bool.false_eq_true,if_false]
    rw [show r k+1 = d k by unfold r d; omega]
  · simp only [advance,append_second,secondCut,mid,last,if_true]
    rw [show d k+1 = r (k+1) by unfold r d; omega]

/-- This is the literal support from part (1), with local indices
mapped back to the columns in (5.27). -/
theorem support_indices (t : ℕ) :
    (nonintegralCoefficientSupport (a t)).image (idx t) = N t := by
  unfold a idx N
  rw [support]
  simp [indices,columns]

theorem update (t : ℕ) (x : Point) :
    lp (t+1) x ↔ lp t x ∧ 0 ≤ x (6+t) ∧
      x (6+t) + 1 = ∑ i ∈ nonintegralCoefficientSupport (a t), x (idx t i) := by
  change rows (t+1) x ∧ (∀ j ≤ width (t+1), 0 ≤ x j) ↔
    (rows t x ∧ ∀ j ≤ width t, 0 ≤ x j) ∧ _
  rw [row_step,show width (t+1) = width t+1 by rw [width_eq,width_eq]; omega,
    show 6+t = width t+1 by rw [width_eq]; omega]
  unfold a idx
  rw [cut_sum]
  constructor
  · rintro ⟨⟨h,e⟩,nn⟩
    exact ⟨⟨h,fun j hj => nn j (by omega)⟩,nn _ le_rfl,e⟩
  · rintro ⟨⟨h,nn⟩,b,e⟩
    refine ⟨⟨h,e⟩,?_⟩
    intro j hj
    rcases Nat.lt_or_eq_of_le hj with l|rfl
    · exact nn j (by omega)
    exact b

theorem newer_column (t : ℕ) : 5+t ∈ N t := by
  rw [← width_eq]
  simp [width,N,columns]

/-- The initial relaxation lies in a box, and (u=1, all other
coordinates zero) is an integer solution even after every cut. -/
theorem initial_box (h : lp 0 x) (j : ℕ) (hj : j ≤ 5) : 0 ≤ x j ∧ x j ≤ 2 := by
  obtain ⟨⟨⟨e,p,q⟩,_,_⟩,nn⟩ := h
  change ∀ j ≤ 5, 0 ≤ x j at nn
  refine ⟨nn _ hj,?_⟩
  have a := nn 1 (by decide)
  have b := nn 2 (by decide)
  have c := nn 3 (by decide)
  have f := nn 4 (by decide)
  have g := nn 5 (by decide)
  rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 by omega) with
    rfl|rfl|rfl|rfl|rfl|rfl <;> linarith

theorem bounded : Bornology.IsBounded
    {v : Fin 6 → ℝ | ∃ x, lp 0 x ∧ ∀ j, v j = x j.val} := by
  apply Bornology.forall_isBounded_image_eval_iff.mp
  intro j
  apply (Metric.isBounded_Icc (0 : ℝ) 2).subset
  rintro _ ⟨v,⟨x,h,e⟩,rfl⟩
  change v j ∈ Set.Icc (0:ℝ) 2
  rw [e]
  exact initial_box h j.val (by omega)

def integerPoint : Point := fun j => if j = 2 then 1 else 0

theorem integer_feasible (t : ℕ) : lp t integerPoint ∧
    ∀ j, integerPoint j ∈ Set.range (Int.cast : ℤ → ℝ) := by
  have pos (k) : 2 < side k := by unfold side; split <;> decide
  have rr (i) : integerPoint (r i) = 0 := if_neg (by unfold r; omega)
  have dd (i) : integerPoint (d i) = 0 := if_neg (by unfold d; omega)
  have ss (i) : integerPoint (side i) = 0 := if_neg (pos i).ne'
  have cc (i) : firstCut i integerPoint ∧ secondCut i integerPoint := by
    simp [firstCut,secondCut,rr,dd,ss,show integerPoint 2 = 1 from rfl]
  refine ⟨⟨⟨by norm_num [original,integerPoint],fun i _ => cc i,fun _ => (cc _).1⟩,?_⟩,?_⟩
  · intro j _
    unfold integerPoint; split <;> norm_num
  intro j
  unfold integerPoint; split
  · exact ⟨1,by norm_num⟩
  exact ⟨0,by norm_num⟩

/-- The integer row coefficients of A(t), evaluated on all current columns.
The objective column is zero in each constraint. -/
def lhs (x : Point) : ℕ → ℝ
  | 0 => 2*x 2 + x 3 + x 4
  | 1 => 6*x 1 + 3*x 5 - x 3 - 2*x 4
  | j+2 => x 2 + x (middle j) + x (width j) - x (width j+1)

def target : ℕ → ℝ
  | 0 => 2
  | 1 => 0
  | _+2 => 1

theorem rows_iff (t : ℕ) (x : Point) :
    rows t x ↔ x 0 = x 1 ∧ ∀ i < 2+t, lhs x i = target i := by
  induction t with
  | zero =>
    change (original x ∧ (∀ i < 0, firstCut i x ∧ secondCut i x) ∧
      (false = true → firstCut 0 x)) ↔ _
    simp only [original,Nat.not_lt_zero,false_implies,forall_const,Bool.false_eq_true,and_true]
    constructor
    · rintro ⟨e,a,b⟩
      refine ⟨e,?_⟩
      intro i hi
      rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl
      · exact a
      simp [lhs,target]; linarith
    · rintro ⟨e,h⟩
      have b := h 1 (by decide)
      simp [lhs,target] at b
      exact ⟨e,h 0 (by decide),by linarith⟩
  | succ t ih =>
    rw [row_step,ih]
    constructor
    · rintro ⟨⟨e,h⟩,cut⟩
      refine ⟨e,fun i hi => ?_⟩
      by_cases l : i < 2+t
      · exact h i l
      rw [show i = t+2 by omega,lhs,target]
      linarith
    · rintro ⟨e,h⟩
      have cut := h (t+2) (by omega)
      rw [lhs,target] at cut
      exact ⟨⟨e,fun i hi => h i (by omega)⟩,by linarith⟩

/-- Insert the basic coordinates, with every nonbasic coordinate zero. -/
def insertB (t : ℕ) (y : ↥(B t) → ℝ) (j : ℕ) :=
  if hj : j ∈ B t then y ⟨j,hj⟩ else 0

def block (t : ℕ) : (↥(B t) → ℝ) →ₗ[ℝ] (Fin (2+t) → ℝ) where
  toFun y i := lhs (insertB t y) i.val
  map_add' y z := by
    have eq : insertB t (y+z) = insertB t y + insertB t z := by
      funext j
      simp only [insertB,Pi.add_apply]
      split <;> simp
    funext i
    simp only [eq,Pi.add_apply]
    rcases i with ⟨_|_|j,h⟩ <;> simp [lhs] <;> ring
  map_smul' a y := by
    have eq : insertB t (a • y) = a • insertB t y := by
      funext j
      simp only [insertB,Pi.smul_apply]
      split <;> simp
    funext i
    simp only [eq,RingHom.id_apply,Pi.smul_apply,smul_eq_mul]
    rcases i with ⟨_|_|j,h⟩ <;> simp [lhs] <;> ring

/-- Beyond the inverse tableau formula, the actual A(t) block on the
proposed basic columns is square and nonsingular. -/
theorem nonsingular (t : ℕ) : Function.Bijective (block t) := by
  have dim : Module.finrank ℝ (↥(B t) → ℝ) = Module.finrank ℝ (Fin (2+t) → ℝ) := by
    rw [Module.finrank_pi,Module.finrank_pi,Fintype.card_coe,Fintype.card_fin,B,basis_size,phase_count]
  suffices inj : Function.Injective (block t) from
    ⟨inj,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank dim).mp inj⟩
  apply (injective_iff_map_eq_zero (block t)).mpr
  intro y hy
  let v := opt t
  let z := insertB t y
  let w := fun j => v j + z (if j = 0 then 1 else j)
  have ev : rows t v := (basic _ _).1
  have ew : rows t w := by
    rw [rows_iff] at ev ⊢
    constructor
    · simp [w,ev.1]
    intro i hi
    have dz : lhs z i = 0 := congrFun hy ⟨i,hi⟩
    have h := ev.2 i hi
    rcases i with _|_|j
    · simp [lhs,w] at dz h ⊢; linarith
    · simp [lhs,w] at dz h ⊢; linarith
    · obtain ⟨a,b⟩ := positions (roundNo j) (oddStep j)
      have l : middle j ≠ 0 := by change mid _ _ ≠ 0; omega
      have m : width j ≠ 0 := by rw [width_eq]; omega
      simp [lhs,w,l,m] at dz h ⊢
      linarith
  have zero (j) (hj : j ∈ N t) (p : j ≠ 0) : w j = v j := by
    have ne : j ∉ B t := fun h => (Finset.mem_sdiff.mp h).2 hj
    simp [w,p,z,insertB,ne]
  obtain ⟨a,b⟩ := positions (roundNo t) (oddStep t)
  have all := unique_on_prefix ew ev (zero 2 (by simp [N,columns]) (by decide))
    (zero _ (by simp [N,columns]) (by omega)) (zero _ (by simp [N,columns]) (by omega))
  funext j
  obtain ⟨p,q⟩ := Finset.mem_Icc.mp (Finset.mem_sdiff.mp j.property).1
  have h := all j.val q
  have nz : j.val ≠ 0 := by omega
  simpa [w,nz,z,insertB,j.property] using h

theorem lex_optimal (t : ℕ) (x : Point) (h : lp t x) :
    toLex (fun i : Fin (6+t) => x i.val) ≤ toLex (fun i : Fin (6+t) => opt t i.val) := by
  rcases unique_optimum h with lt|eq
  · exact le_of_lt ⟨0,fun i hi => (not_lt_of_ge (Fin.zero_le i) hi).elim,lt⟩
  have e : (fun i : Fin (6+t) => x i.val) = fun i => opt t i.val := by
    funext i
    exact eq _ (by change i.val ≤ width t; rw [width_eq]; omega)
  rw [e]

theorem zero_nonbasic (t : ℕ) (j : ℕ) (hj : j ∈ N t) : opt t j = 0 := by
  obtain ⟨_,a,b,c⟩ := basic (roundNo t) (oddStep t)
  simp only [N,columns,Finset.mem_insert,Finset.mem_singleton] at hj
  rcases hj with rfl|rfl|rfl
  · exact a
  · exact b
  exact c

theorem initial_integer_optimum :
    IsGreatest {z : ℝ | ∃ x : Point, lp 0 x ∧ x 0 = z ∧
      ∀ j, 1 ≤ j → j ≤ 5 → x j ∈ Set.range (Int.cast : ℤ → ℝ)} 0 := by
  refine ⟨⟨integerPoint,(integer_feasible 0).1,by simp [integerPoint],
    fun j _ _ => (integer_feasible 0).2 j⟩,?_⟩
  rintro z ⟨x,h,rfl,hint⟩
  have le : x 0 ≤ opt 0 0 := by
    rcases unique_optimum h with lt|eq
    · exact lt.le
    exact (eq _ (Nat.zero_le _)).le
  obtain ⟨m,hm⟩ := hint 1 le_rfl (by decide)
  have e : x 0 = (m:ℝ) := h.1.1.1.trans hm.symm
  have l : (m:ℝ) < 1 := e ▸ le.trans_lt (objective_bounds _ _).2
  have h1 : m < 1 := by exact_mod_cast l
  rw [e]
  exact_mod_cast (show m ≤ 0 by omega)

/-- The two stopping alternatives on p. 215. Even a tie with an integral
optimum in some other basis would be detected by the second alternative. -/
def stop (t : ℕ) : Prop :=
  (¬ ∃ x, lp t x) ∨
    ∃ x : Point, lp t x ∧ (∀ y, lp t y → y 0 ≤ x 0) ∧
      ∀ j, 1 ≤ j → j ≤ 5 → x j ∈ Set.range (Int.cast : ℤ → ℝ)

theorem never_stops (t : ℕ) : ¬ stop t := by
  have v : lp t (opt t) := feasible_vertex _ _
  rintro (no|⟨x,h,maximal,integ⟩)
  · exact no ⟨_,v⟩
  rcases unique_optimum h with lt|eq
  · exact lt.not_ge (maximal _ v)
  have e : x 1 = opt t 1 := eq 1 (by change 1 ≤ width t; rw [width_eq]; omega)
  have a := integ 1 le_rfl (by decide)
  rw [e] at a
  exact (first_fractional (roundNo t) (oddStep t)).2 a

lemma even_phase (k : ℕ) : phase (2*k) = (k,false) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [show 2*(k+1) = 2*k+1+1 by omega,phase,phase,ih]; rfl

theorem optimal_values (k : ℕ) :
    opt (2*k) 0 = 4 / (3*scale k) ∧ opt (2*k+1) 0 = 1 / scale k := by
  unfold opt roundNo oddStep
  rw [phase,even_phase]
  change vertex k false 0 = _ ∧ vertex k true 0 = _
  have h : 0 < scale k := by linarith [scale_ge k]
  constructor
  · exact (eq_div_iff (by positivity : 3 * scale k ≠ 0)).mpr
      (by rw [mul_comm]; exact objective_value k false)
  have q : 3*scale k * vertex k true 0 = 3 := objective_value k true
  exact (eq_div_iff h.ne').mpr (by linarith)

/-- Every item in this certificate is proved below from the two original
equations and the previously adjoined support rows. -/
structure Round (t : ℕ) : Prop where
  size : width t = 5 + t
  system : ∀ x, rows t x ↔ x 0 = x 1 ∧ ∀ i < 2+t, lhs x i = target i
  square : (B t).card = 2+t
  invertible : Function.Bijective (block t)
  feasible : lp t (opt t)
  basic : ∀ j ∈ N t, opt t j = 0
  tableau : ∀ x, rows t x → ∑ i : Fin 4, (a t i : ℝ) * x (idx t i) = opt t 0
  lexBasis : ∀ j ∈ N t, ∃ i, idx t i = j ∧ 0 < j ∧ 0 < a t i ∧ a t i < 1
  lexMax : ∀ x, lp t x →
    toLex (fun i : Fin (6+t) => x i.val) ≤ toLex (fun i : Fin (6+t) => opt t i.val)
  firstRow : opt t 0 ∉ Set.range (Int.cast : ℤ → ℝ)
  fractionalVariable : opt t 1 ∉ Set.range (Int.cast : ℤ → ℝ)
  support_eq : (nonintegralCoefficientSupport (a t)).image (idx t) = N t
  latest : 5+t ∈ N t
  next : ∀ x, lp (t+1) x ↔ lp t x ∧ 0 ≤ x (6+t) ∧
    x (6+t) + 1 = ∑ i ∈ nonintegralCoefficientSupport (a t), x (idx t i)

theorem verified_round (t : ℕ) : Round t where
  size := width_eq t
  system := rows_iff t
  square := by rw [B,basis_size,phase_count]
  invertible := nonsingular t
  feasible := feasible_vertex _ _
  basic := zero_nonbasic t
  tableau := fun _ h => (row_identity h).trans (rhs_eq _ _)
  lexBasis := lex_basis _ _
  lexMax := lex_optimal t
  firstRow := (first_fractional _ _).1
  fractionalVariable := (first_fractional _ _).2
  support_eq := support_indices t
  latest := newer_column t
  next := update t

/-- Exercise 5.14(2) fails for the growing formulation (5.27), even with
a bounded initial relaxation and an integer optimum that survives all cuts. -/
theorem exercise_5_14_dynamic_counterexample :
    Bornology.IsBounded {v : Fin 6 → ℝ | ∃ x, lp 0 x ∧ ∀ j, v j = x j.val} ∧
    IsGreatest {z : ℝ | ∃ x : Point, lp 0 x ∧ x 0 = z ∧
      ∀ j, 1 ≤ j → j ≤ 5 → x j ∈ Set.range (Int.cast : ℤ → ℝ)} 0 ∧
    (∀ t, lp t integerPoint ∧ ∀ j, integerPoint j ∈ Set.range (Int.cast : ℤ → ℝ)) ∧
    (∀ t, Round t) ∧ ¬ ∃ t, stop t :=
  ⟨bounded,initial_integer_optimum,integer_feasible,verified_round,
    fun ⟨t,h⟩ => never_stops t h⟩

/-- The cuts respect *every* integral point of the previous relaxation.
Cast the actual tableau equation to ℚ and invoke part (1). -/
theorem valid_at_stage (t : ℕ) (h : lp t x)
    (integer : ∀ j ≤ width t, ∃ z : ℤ, x j = (z : ℝ)) :
    1 ≤ ∑ i ∈ nonintegralCoefficientSupport (a t), x (idx t i) := by
  have range (i : Fin 4) : idx t i ≤ width t := by
    obtain ⟨p,q⟩ := positions (roundNo t) (oddStep t)
    unfold idx indices width
    fin_cases i
    · exact Nat.zero_le _
    · exact p.le.trans q.le
    · exact q.le
    exact le_rfl
  choose v hv using fun i => integer _ (range i)
  have mem : v ∈ exercise514SolutionSet (a t) (rhs (roundNo t) (oddStep t)) := by
    constructor
    · intro i
      have p := h.2 _ (range i)
      rw [hv] at p
      exact_mod_cast p
    · have eq := row_identity h.1
      change ∑ i : Fin 4, (a t i : ℝ) * x (idx t i) = _ at eq
      simp_rw [hv] at eq
      apply Rat.cast_injective (α := ℝ)
      simpa only [Rat.cast_sum,Rat.cast_mul,Rat.cast_intCast] using eq
  simp_rw [hv]
  exact cut_valid _ _ v mem

/-- Each support is still zero at the old optimum. Consequently the
fresh cut removes that optimum and the new objective strictly decreases. -/
theorem strict_decrease (t : ℕ) : opt (t+1) 0 < opt t 0 := by
  obtain ⟨h,nn,eq⟩ := (update t _).mp (verified_round (t+1)).feasible
  rcases unique_optimum h with lt|e
  · exact lt
  exfalso
  have vanish : ∑ i ∈ nonintegralCoefficientSupport (a t), opt (t+1) (idx t i) = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    have mem : idx t i ∈ N t := by rw [← support_indices]; exact Finset.mem_image_of_mem _ hi
    have le : idx t i ≤ width t := by
      obtain ⟨p,q⟩ := positions (roundNo t) (oddStep t)
      simp only [N,columns,Finset.mem_insert,Finset.mem_singleton] at mem
      unfold width
      omega
    exact (e _ le).trans (zero_nonbasic _ _ mem)
  linarith

end
end Support514
