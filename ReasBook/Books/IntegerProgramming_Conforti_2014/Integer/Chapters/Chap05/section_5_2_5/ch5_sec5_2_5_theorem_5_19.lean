/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Order.PiLex
import Mathlib.Data.Int.LeastGreatest
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap05.section_5_2_4.ch5_sec5_2_4_definition_5_2_4_extra_1

-- Domain-style sampling for this refine pass:
-- * primary domain: stage-indexed lexicographic cutting-plane algorithms for pure integer programs
-- * source-facing/core owner: `GomoryLexicographicCuttingPlaneMethod`
-- * nearby owner patterns inspected:
--   `PeriodicGomoryFractionalCuttingPlaneMethod.toGomoryLexicographicCuttingPlaneMethod`,
--   `MixedIntegerGomoryLexicographicCuttingPlaneMethod.toGomoryLexicographicCuttingPlaneMethod`,
--   and `EllipsoidFeasibilityMethod.StopsAt`
-- * primitive data: the stagewise iterate, stopping-row selector, and cut/relaxation data
-- * derived API: `StopsAt`, `stopsAt_iff`, and the finiteness/termination consequences

-- Declarations for this item will be appended below by the statement pipeline.

section Theorem519

/-- A stage-indexed execution of Gomory's lexicographic cutting plane method for a bounded pure
integer program. At stage `t`, the iterate `iterates t` records the lexicographically optimal
tableau solution `(x̄₀ᵗ, …, x̄ₙᵗ)`, `selectedRow t` is the tableau row used to generate the next
Gomory cut, `relaxation t` is the current stage relaxation in the original decision variables, and
`cutColumns t`, `cutCoeff t`, `cutRhs t` record the Gomory fractional cut that is appended at a
nonterminal stage. -/
structure GomoryLexicographicCuttingPlaneMethod (n : ℕ) where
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
  cutColumns : ℕ → Finset (Fin n)
  cutCoeff : ℕ → Fin n → ℚ
  cutRhs : ℕ → ℚ
  relaxation_step :
    ∀ ⦃t : ℕ⦄ ⦃k : Fin (n + 1)⦄, selectedRow t = some k →
      relaxation (t + 1) =
        relaxation t ∩ gomory_fractional_cut (cutColumns t) (cutCoeff t) (cutRhs t)
  lexicographically_nonincreasing :
    ∀ t : ℕ, toLex (iterates (t + 1)) ≤ toLex (iterates t)
  selectedRow_spec :
    ∀ ⦃t : ℕ⦄ ⦃k : Fin (n + 1)⦄, selectedRow t = some k →
      (∀ i : Fin (n + 1), i < k → iterates t i ∈ Set.range (Int.cast : ℤ → ℝ)) ∧
        iterates t k ∉ Set.range (Int.cast : ℤ → ℝ)
  strict_progress_on_fractional_step :
    ∀ ⦃t : ℕ⦄ ⦃k : Fin (n + 1)⦄, selectedRow t = some k →
      toLex (iterates (t + 1)) < toLex (iterates t)
  selectedRow_eventually_forces_floor :
    ∀ ⦃t : ℕ⦄ ⦃k : Fin (n + 1)⦄,
      selectedRow t = some k →
      ∀ {m : ℤ},
      iterates t k < (m : ℝ) + 1 →
      (∀ i : Fin (n + 1), i < k →
        ∃ z : ℤ, ∀ s ≥ t + 1, iterates s i = (z : ℝ)) →
      ∀ s ≥ t + 1, iterates s k ≤ (m : ℝ)

namespace GomoryLexicographicCuttingPlaneMethod

/-- A run stops at stage `t` when no new tableau row is selected to generate a Gomory cut. -/
def StopsAt {n : ℕ} (A : GomoryLexicographicCuttingPlaneMethod n) (t : ℕ) : Prop :=
  A.selectedRow t = none

/-- A run stops exactly when the current tableau solution is integral in every coordinate. -/
@[simp] theorem stopsAt_iff
    {n : ℕ} (A : GomoryLexicographicCuttingPlaneMethod n) (t : ℕ) :
    A.StopsAt t ↔
      ∀ k : Fin (n + 1), A.iterates t k ∈ Set.range (Int.cast : ℤ → ℝ) :=
  A.selectedRow_none_iff t

/-- At every nonterminal stage, some fractional tableau row is selected for the next Gomory cut. -/
theorem exists_selectedRow_of_not_stopsAt
    {n : ℕ} (A : GomoryLexicographicCuttingPlaneMethod n) {t : ℕ}
    (ht : ¬ A.StopsAt t) :
    ∃ k : Fin (n + 1), A.selectedRow t = some k := by
  cases hrow : A.selectedRow t with
  | none =>
      exact False.elim (ht hrow)
  | some k =>
      exact ⟨k, rfl⟩

/-- At every nonterminal stage, the next relaxation is obtained by adjoining the recorded Gomory
fractional cut. -/
theorem relaxation_step_of_not_stopsAt
    {n : ℕ} (A : GomoryLexicographicCuttingPlaneMethod n) {t : ℕ}
    (ht : ¬ A.StopsAt t) :
    A.relaxation (t + 1) =
      A.relaxation t ∩ gomory_fractional_cut (A.cutColumns t) (A.cutCoeff t) (A.cutRhs t) := by
  obtain ⟨k, hk⟩ := A.exists_selectedRow_of_not_stopsAt ht
  exact A.relaxation_step hk

/-- At every nonterminal stage, the selected row witnesses the smallest fractional coordinate in
the current tableau solution. -/
theorem exists_selectedRow_spec_of_not_stopsAt
    {n : ℕ} (A : GomoryLexicographicCuttingPlaneMethod n) {t : ℕ}
    (ht : ¬ A.StopsAt t) :
    ∃ k : Fin (n + 1),
      (∀ i : Fin (n + 1), i < k → A.iterates t i ∈ Set.range (Int.cast : ℤ → ℝ)) ∧
        A.iterates t k ∉ Set.range (Int.cast : ℤ → ℝ) := by
  obtain ⟨k, hk⟩ := A.exists_selectedRow_of_not_stopsAt ht
  exact ⟨k, A.selectedRow_spec hk⟩

/-- At every nonterminal stage, the lexicographic tableau iterate decreases strictly. -/
theorem strict_progress_on_fractional_step_of_not_stopsAt
    {n : ℕ} (A : GomoryLexicographicCuttingPlaneMethod n) {t : ℕ}
    (ht : ¬ A.StopsAt t) :
    toLex (A.iterates (t + 1)) < toLex (A.iterates t) := by
  obtain ⟨k, hk⟩ := A.exists_selectedRow_of_not_stopsAt ht
  exact A.strict_progress_on_fractional_step hk

/-- Helper for Theorem 5.19: once every coordinate below `k` has stabilized, lexicographic
monotonicity turns the tail of the `k`th coordinate into an antitone sequence. -/
theorem coordinateAntitoneOfStablePrefix
    {n : ℕ} (A : GomoryLexicographicCuttingPlaneMethod n)
    {k : Fin (n + 1)} {T : ℕ}
    (hstable :
      ∀ i : Fin (n + 1), i < k → ∃ z : ℤ, ∀ s ≥ T, A.iterates s i = (z : ℝ)) :
    Antitone (fun u : ℕ ↦ A.iterates (T + u) k) := by
  -- Compare consecutive tail terms through the lexicographic order and the frozen lower prefix.
  refine antitone_nat_of_succ_le ?_
  intro u
  have hlex :
      toLex (A.iterates (T + (u + 1))) ≤ toLex (A.iterates (T + u)) := by
    simpa [Nat.add_assoc] using A.lexicographically_nonincreasing (T + u)
  refine Pi.apply_le_of_toLex hlex ?_
  intro j hj
  obtain ⟨z, hz⟩ := hstable j hj
  calc
    A.iterates (T + (u + 1)) j = (z : ℝ) := hz _ (by omega)
    _ = A.iterates (T + u) j := by
      symm
      exact hz _ (by omega)

/-- Helper for Theorem 5.19: if every coordinate below `k` is already a fixed integer and the
`k`th coordinate is still fractional, then the selected Gomory row must be `k`. -/
theorem selectedRowEqOfFractionalCoordinateOfStablePrefix
    {n : ℕ} (A : GomoryLexicographicCuttingPlaneMethod n)
    {k : Fin (n + 1)} {T t : ℕ}
    (hTt : T ≤ t)
    (hstable :
      ∀ i : Fin (n + 1), i < k → ∃ z : ℤ, ∀ s ≥ T, A.iterates s i = (z : ℝ))
    (hk_frac : A.iterates t k ∉ Set.range (Int.cast : ℤ → ℝ)) :
    A.selectedRow t = some k := by
  -- A fractional `k`th coordinate rules out termination at stage `t`.
  have hnotStop : ¬ A.StopsAt t := by
    intro ht
    exact hk_frac ((A.stopsAt_iff t).1 ht k)
  obtain ⟨r, hr⟩ := A.exists_selectedRow_of_not_stopsAt hnotStop
  -- The selected row cannot lie below or above `k`, so it must be exactly `k`.
  by_cases hrk : r = k
  · simpa [hrk] using hr
  · cases lt_or_gt_of_ne hrk with
    | inl hr_lt =>
        obtain ⟨z, hz⟩ := hstable r hr_lt
        have hr_int : A.iterates t r ∈ Set.range (Int.cast : ℤ → ℝ) := by
          exact ⟨z, (hz _ hTt).symm⟩
        exact False.elim ((A.selectedRow_spec hr).2 hr_int)
    | inr hk_lt =>
        exact False.elim (hk_frac ((A.selectedRow_spec hr).1 k hk_lt))

/-- Helper for Theorem 5.19: if every coordinate below `k` is eventually a fixed integer, then
the `k`th coordinate also eventually becomes a fixed integer. -/
theorem coordinateEventuallyIntegralAndConstantOfStablePrefix
    {n : ℕ} (A : GomoryLexicographicCuttingPlaneMethod n)
    {k : Fin (n + 1)} {T : ℕ}
    (hstable :
      ∀ i : Fin (n + 1), i < k → ∃ z : ℤ, ∀ s ≥ T, A.iterates s i = (z : ℝ)) :
    ∃ U : ℕ, T ≤ U ∧ ∃ z : ℤ, ∀ s ≥ U, A.iterates s k = (z : ℝ) := by
  -- First freeze the lower coordinates and read off antitonicity of the `k`th tail.
  let tail : ℕ → ℝ := fun u ↦ A.iterates (T + u) k
  have htail_antitone : Antitone tail :=
    A.coordinateAntitoneOfStablePrefix hstable
  obtain ⟨R, hball⟩ := A.bounded_feasibleRegion.subset_ball (A.iterates T)
  have hRpos : 0 < R := by
    have hcenter : A.iterates T ∈ Metric.ball (A.iterates T) R :=
      hball (A.iterates_mem_feasibleRegion T)
    simpa using hcenter
  have hlower_real : ∀ u : ℕ, A.iterates T k - R ≤ tail u := by
    intro u
    have hmem : A.iterates (T + u) ∈ Metric.ball (A.iterates T) R :=
      hball (A.iterates_mem_feasibleRegion (T + u))
    have hcoord_lt : dist (tail u) (A.iterates T k) < R := by
      exact (dist_pi_lt_iff hRpos).1 hmem k
    have hcoord_le : |tail u - A.iterates T k| ≤ R := le_of_lt (by
      simpa [tail, Real.dist_eq] using hcoord_lt)
    have hleft : -R ≤ tail u - A.iterates T k := (abs_le.mp hcoord_le).1
    simpa [tail, sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using
      add_le_add_right hleft (A.iterates T k)
  let lower : ℤ := Int.floor (A.iterates T k - R)
  have hlower_int : ∀ u : ℕ, lower ≤ Int.floor (tail u) := by
    intro u
    exact Int.floor_mono (hlower_real u)
  have hfloor_antitone : Antitone (fun u : ℕ ↦ Int.floor (tail u)) := by
    intro u v huv
    exact Int.floor_mono (htail_antitone huv)
  let floorGap : ℕ → ℕ := fun u ↦ Int.toNat (Int.floor (tail u) - lower)
  have hfloorGap_antitone : Antitone floorGap := by
    intro u v huv
    dsimp [floorGap]
    have hu : lower ≤ Int.floor (tail u) := hlower_int u
    have hv : lower ≤ Int.floor (tail v) := hlower_int v
    have huv' : Int.floor (tail v) ≤ Int.floor (tail u) := hfloor_antitone huv
    omega
  -- The floor tail lives in a bounded antitone sequence of naturals, so it eventually freezes.
  obtain ⟨u0, hu0⟩ := WellFoundedLT.antitone_chain_condition hfloorGap_antitone
  let m : ℤ := Int.floor (tail u0)
  have hfloor_const : ∀ u ≥ u0, Int.floor (tail u) = m := by
    intro u hu
    have hu_eq : floorGap u0 = floorGap u := hu0 u hu
    dsimp [floorGap] at hu_eq
    have hu0_lower : lower ≤ Int.floor (tail u0) := hlower_int u0
    have hu_lower : lower ≤ Int.floor (tail u) := hlower_int u
    dsimp [m]
    omega
  let U := T + u0
  -- If the first floor-stable iterate is already integral, the coordinate is fixed immediately.
  by_cases hU_int : A.iterates U k ∈ Set.range (Int.cast : ℤ → ℝ)
  · rcases hU_int with ⟨z, hzU⟩
    have hm_eq_z : m = z := by
      calc
        m = Int.floor (A.iterates U k) := by
          simp [m, U, tail]
        _ = Int.floor (z : ℝ) := by rw [hzU]
        _ = z := Int.floor_intCast z
    refine ⟨U, by omega, z, ?_⟩
    intro s hs
    have hTs : T ≤ s := le_trans (by omega) hs
    have hs_ge_u0 : u0 ≤ s - T := by omega
    have hfloor_s : Int.floor (A.iterates s k) = m := by
      have hs' := hfloor_const (s - T) hs_ge_u0
      simpa [m, tail, Nat.add_sub_of_le hTs] using hs'
    have hle_s : A.iterates s k ≤ (z : ℝ) := by
      have hs' := htail_antitone hs_ge_u0
      simpa [tail, U, hzU, Nat.add_sub_of_le hTs] using hs'
    have hge_s : (z : ℝ) ≤ A.iterates s k := by
      have hfloor_le := Int.floor_le (A.iterates s k)
      rw [hfloor_s, hm_eq_z] at hfloor_le
      exact hfloor_le
    exact le_antisymm hle_s hge_s
  · -- Otherwise the selected row is exactly `k`, so the cut forces all later values down to the
    -- frozen floor, and the constant floor value upgrades this to equality.
    have hrow : A.selectedRow U = some k :=
      A.selectedRowEqOfFractionalCoordinateOfStablePrefix
        (T := T) (t := U) (by omega) hstable hU_int
    have hbelow_m_plus_one : A.iterates U k < (m : ℝ) + 1 := by
      dsimp [m, U, tail]
      exact Int.lt_floor_add_one (tail u0)
    have hforce :
        ∀ s ≥ U + 1, A.iterates s k ≤ (m : ℝ) := by
      apply A.selectedRow_eventually_forces_floor hrow hbelow_m_plus_one
      intro i hi
      obtain ⟨z, hz⟩ := hstable i hi
      exact ⟨z, fun s hs ↦ hz s (by omega)⟩
    refine ⟨U + 1, by omega, m, ?_⟩
    intro s hs
    have hTs : T ≤ s := le_trans (by omega) hs
    have hs_ge_u0 : u0 ≤ s - T := by omega
    have hfloor_s : Int.floor (A.iterates s k) = m := by
      have hs' := hfloor_const (s - T) hs_ge_u0
      simpa [m, tail, Nat.add_sub_of_le hTs] using hs'
    have hle_s : A.iterates s k ≤ (m : ℝ) := hforce s hs
    have hge_s : (m : ℝ) ≤ A.iterates s k := by
      simpa [hfloor_s] using Int.floor_le (A.iterates s k)
    exact le_antisymm hle_s hge_s

/-- Helper for Theorem 5.19: every initial coordinate block eventually stabilizes to one fixed
integer vector. -/
theorem prefixCoordinatesEventuallyIntegralAndConstant
    {n : ℕ} (A : GomoryLexicographicCuttingPlaneMethod n)
    (k : Fin (n + 1)) :
    ∃ T : ℕ, ∀ i : Fin (n + 1), i ≤ k → ∃ z : ℤ, ∀ t ≥ T, A.iterates t i = (z : ℝ) := by
  refine Fin.induction ?_ ?_ k
  · -- The zero-th coordinate has no smaller coordinates, so the stabilization lemma applies
    -- directly with an empty prefix hypothesis.
    obtain ⟨T, -, z, hz⟩ :=
      A.coordinateEventuallyIntegralAndConstantOfStablePrefix
        (k := (0 : Fin (n + 1))) (T := 0) (by
          intro i hi
          exact False.elim (not_lt_of_ge (Fin.zero_le i) hi))
    refine ⟨T, ?_⟩
    intro i hi
    have hi_zero : i = 0 := le_antisymm hi (Fin.zero_le i)
    subst hi_zero
    exact ⟨z, hz⟩
  · intro k ih
    rcases ih with ⟨T, hT⟩
    obtain ⟨U, hTU, z, hz⟩ :=
      A.coordinateEventuallyIntegralAndConstantOfStablePrefix
        (k := k.succ) (T := T) (by
          intro i hi
          exact hT i ((Fin.le_castSucc_iff).2 hi))
    refine ⟨U, ?_⟩
    intro i hi
    by_cases hik : i = k.succ
    · subst hik
      exact ⟨z, hz⟩
    · have hi_lt : i < k.succ := lt_of_le_of_ne hi hik
      obtain ⟨zi, hzi⟩ := hT i ((Fin.le_castSucc_iff).2 hi_lt)
      exact ⟨zi, fun t ht ↦ hzi t (le_trans hTU ht)⟩

/-- The lexicographic Gomory iterate sequence takes only finitely many values. -/
theorem finite_iterates
    {n : ℕ} (A : GomoryLexicographicCuttingPlaneMethod n) :
    Set.Finite (Set.range A.iterates) := by
  -- Route correction: first freeze the full coordinate vector, then restrict the range to a
  -- finite initial segment of stages.
  obtain ⟨T, hT⟩ := A.prefixCoordinatesEventuallyIntegralAndConstant (Fin.last n)
  have hconst : ∀ t ≥ T, A.iterates t = A.iterates T := by
    intro t ht
    funext i
    obtain ⟨z, hz⟩ := hT i (Fin.le_last i)
    rw [hz t ht, hz T le_rfl]
  refine (Set.finite_range (fun s : Fin (T + 1) ↦ A.iterates s)).subset ?_
  rintro _ ⟨t, rfl⟩
  by_cases ht : t ≤ T
  · exact ⟨⟨t, Nat.lt_succ_of_le ht⟩, rfl⟩
  · refine ⟨⟨T, Nat.lt_succ_self T⟩, ?_⟩
    symm
    exact hconst t (by omega)

end GomoryLexicographicCuttingPlaneMethod

/-- Each coordinate of the lexicographic Gomory iterate sequence eventually becomes integral and
then remains unchanged. -/
theorem gomory_lexicographic_coordinate_eventually_integral_and_constant
    {n : ℕ} (A : GomoryLexicographicCuttingPlaneMethod n) :
    ∀ k : Fin (n + 1), ∃ T : ℕ, ∀ t ≥ T,
      A.iterates t k ∈ Set.range (Int.cast : ℤ → ℝ) ∧
        A.iterates (t + 1) k = A.iterates t k := by
  intro k
  -- Specialize the prefix-stabilization statement to the chosen coordinate.
  obtain ⟨T, hT⟩ := A.prefixCoordinatesEventuallyIntegralAndConstant k
  obtain ⟨z, hz⟩ := hT k le_rfl
  refine ⟨T, ?_⟩
  intro t ht
  constructor
  · exact ⟨z, (hz t ht).symm⟩
  · rw [hz (t + 1) (by omega), hz t ht]

/-- Theorem 5.19. Gomory's lexicographic cutting plane method terminates in a finite number of
iterations. -/
theorem gomory_lexicographic_cutting_plane_method_terminates
    {n : ℕ} (A : GomoryLexicographicCuttingPlaneMethod n) :
    ∃ T : ℕ, A.StopsAt T := by
  -- Once every coordinate has stabilized to an integer, the stopping criterion becomes immediate.
  obtain ⟨T, hT⟩ := A.prefixCoordinatesEventuallyIntegralAndConstant (Fin.last n)
  refine ⟨T, ?_⟩
  rw [A.stopsAt_iff]
  intro k
  obtain ⟨z, hz⟩ := hT k (Fin.le_last k)
  exact ⟨z, (hz T le_rfl).symm⟩

/-! The tableau version below does not require either progress field of the
abstract execution above. Project onto rows 0,...,n. For a nonbasic original
variable include its identity xᵢ - xᵢ = 0 as a row. The lexicographic basis
rule (first nonzero column entry positive, earlier than the column index)
then implies that every negative entry has a positive entry above it,
including in such identity rows. The number of nonbasic columns can vary. -/

namespace GomoryTableau

variable {n : ℕ}

/-- The equations of the old tableau evaluated at a new feasible point.
The entries of z are the values at this point of the old nonbasic variables
(including cut slacks). The projected tableau can have zero columns. -/
structure Pivot (x y : Fin (n + 1) → ℝ) where
  m : ℕ
  a : Fin (n + 1) → Fin m → ℝ
  z : Fin m → ℝ
  nonneg : ∀ j, 0 ≤ z j
  lexBasis : ∀ j, (∀ i, a i j = 0) ∨
    ∃ h, 0 < a h j ∧ ∀ i, i < h → a i j = 0
  tableau : ∀ i, y i + ∑ j, a i j * z j = x i
  row : Fin (n + 1)
  fractional : x row ∉ Set.range (Int.cast : ℤ → ℝ)
  first : ∀ i, i < row → x i ∈ Set.range (Int.cast : ℤ → ℝ)

/-- Append (5.29) with its nonnegative slack eliminated. -/
structure Step (x y : Fin (n + 1) → ℝ) extends Pivot x y where
  cut : y row + ∑ j, (⌊a row j⌋ : ℝ) * z j ≤ (⌊x row⌋ : ℝ)

variable {x y : Fin (n + 1) → ℝ}

/-- No column active in the next point can have a negative entry in row
k if the preceding coordinates agree. A positive entry above it would
contribute strictly positively to an earlier row with zero total. -/
theorem Pivot.active_nonneg (s : Pivot x y) (k : Fin (n + 1))
    (hfix : ∀ i, i < k → y i = x i) :
    ∀ j, 0 < s.z j → 0 ≤ s.a k j := by
  induction k using WellFoundedLT.induction with
  | ind k ih =>
    intro j hj
    by_contra! hneg
    rcases s.lexBasis j with hz | ⟨i,hpos,hfirst⟩
    · exact hneg.ne (hz k)
    have hi : i < k := by
      rcases lt_trichotomy i k with h | h | h
      · exact h
      · subst i; exact (hneg.not_ge hpos.le).elim
      · exact (hneg.ne (hfirst k h)).elim
    have hn : ∀ l ∈ Finset.univ, 0 ≤ s.a i l * s.z l := by
      intro l _
      rcases (s.nonneg l).eq_or_lt with he | hl
      · rw [← he, mul_zero]
      · exact mul_nonneg (ih i hi (fun r hr => hfix r (hr.trans hi)) l hl) hl.le
    have he := s.tableau i
    rw [hfix i hi, add_eq_left] at he
    exact (mul_pos hpos hj).ne' ((Finset.sum_eq_zero_iff_of_nonneg hn).mp he j
      (Finset.mem_univ _))

theorem Pivot.coord_le (s : Pivot x y) (k : Fin (n + 1))
    (hfix : ∀ i, i < k → y i = x i) : y k ≤ x k := by
  rw [← s.tableau k]
  apply le_add_of_nonneg_right
  refine Finset.sum_nonneg ?_
  intro j _
  rcases (s.nonneg j).eq_or_lt with he | hj
  · rw [← he, mul_zero]
  · exact mul_nonneg (s.active_nonneg k hfix j hj) hj.le

theorem Step.floor_le (s : Step x y)
    (hfix : ∀ i, i < s.row → y i = x i) : y s.row ≤ (⌊x s.row⌋ : ℝ) := by
  refine le_trans (le_add_of_nonneg_right ?_) s.cut
  refine Finset.sum_nonneg ?_
  intro j _
  rcases (s.nonneg j).eq_or_lt with he | hj
  · rw [← he, mul_zero]
  · have h := Int.floor_nonneg.mpr (s.active_nonneg _ hfix j hj)
    exact mul_nonneg (by exact_mod_cast h) hj.le

theorem Step.strict (s : Step x y) : toLex y < toLex x := by
  have hle : toLex y ≤ toLex x := by
    by_contra! h
    obtain ⟨k, he, hlt⟩ := h
    exact (s.coord_le k (fun i hi => (he i hi).symm)).not_gt hlt
  refine lt_of_le_of_ne hle ?_
  intro he
  have hy : y = x := toLex.injective he
  have h := s.floor_le (fun i _ => congrFun hy i)
  rw [congrFun hy s.row] at h
  exact s.fractional ⟨_, le_antisymm (Int.floor_le _) h⟩

/-- The common stabilization argument for fractional and mixed cuts. -/
theorem no_infinite_pivots {P : Set (Fin (n + 1) → ℝ)} (hb : Bornology.IsBounded P)
    (v : ℕ → Fin (n + 1) → ℝ) (hv : ∀ t, v t ∈ P)
    (step : ∀ t, Pivot (v t) (v (t + 1)))
    (rounded : ∀ t, (∀ i, i < (step t).row → v (t+1) i = v t i) →
      v (t+1) (step t).row ≤ (⌊v t (step t).row⌋ : ℝ)) : False := by
  have stable (k : Fin (n + 1)) :
      ∃ T : ℕ, ∀ i ≤ k, ∃ z : ℤ, ∀ t ≥ T, v t i = (z : ℝ) := by
    induction k using WellFoundedLT.induction with
    | ind k ih =>
      have hprefix : ∃ T : ℕ, ∀ i < k, ∃ z : ℤ, ∀ t ≥ T, v t i = (z : ℝ) := by
        by_cases h : k = 0
        · subst k
          exact ⟨0, fun i hi => (not_lt_of_ge (Fin.zero_le i) hi).elim⟩
        · let r : Fin (n + 1) := ⟨k.val - 1, by omega⟩
          have hk : 0 < k.val := Nat.pos_of_ne_zero (fun h0 => h (Fin.ext h0))
          obtain ⟨T, ht⟩ := ih r (by change k.val - 1 < k.val; omega)
          exact ⟨T, fun i hi => ht i (by change i.val ≤ k.val - 1; omega)⟩
      obtain ⟨T, ht⟩ := hprefix
      have hfix (t : ℕ) (h : T ≤ t) (i : Fin (n + 1)) (hi : i < k) :
          v (t + 1) i = v t i := by
        obtain ⟨z, hz⟩ := ht i hi
        rw [hz t h, hz _ (by omega)]
      obtain ⟨R, hR⟩ := hb.subset_ball (v T)
      have hp : 0 < R := by
        have h : v T ∈ Metric.ball (v T) R := hR (hv T)
        simpa using h
      let F : ℤ → Prop := fun m => ∃ t ≥ T, ⌊v t k⌋ = m
      have hbd : ∃ b : ℤ, ∀ m, F m → b ≤ m := by
        refine ⟨⌊v T k - R⌋, ?_⟩
        rintro _ ⟨t, _, rfl⟩
        have hd := (dist_pi_lt_iff hp).mp (hR (hv t)) k
        rw [Real.dist_eq, abs_lt] at hd
        exact Int.floor_mono (by linarith)
      obtain ⟨m, ⟨t, htT, htm⟩, hmin⟩ :=
        Int.exists_least_of_bdd hbd ⟨_, T, le_rfl, rfl⟩
      have hnext : v (t + 1) k ≤ (m : ℝ) := by
        by_cases hi : v t k ∈ Set.range (Int.cast : ℤ → ℝ)
        · obtain ⟨z, hz⟩ := hi
          rw [← htm, ← hz, Int.floor_intCast, hz]
          exact (step t).coord_le k (hfix t htT)
        · have hrow : (step t).row = k := by
            rcases lt_trichotomy (step t).row k with h | h | h
            · obtain ⟨z,hz⟩ := ht _ h
              exact ((step t).fractional ⟨z, (hz t htT).symm⟩).elim
            · exact h
            · exact (hi ((step t).first k h)).elim
          rw [← htm, ← hrow]
          exact rounded t (by rw [hrow]; exact hfix t htT)
      refine ⟨t + 1, ?_⟩
      intro i hi
      rcases hi.eq_or_lt with rfl | h
      · refine ⟨m, ?_⟩
        intro u hu
        have hu' : v u i ≤ (m : ℝ) := by
          induction u, hu using Nat.le_induction with
          | base => exact hnext
          | succ u hu ihu => exact ((step u).coord_le i (hfix u (by omega))).trans ihu
        exact le_antisymm hu' ((Int.cast_le.mpr (hmin _ ⟨u, by omega, rfl⟩)).trans
          (Int.floor_le _))
      · obtain ⟨z, hz⟩ := ht _ h
        exact ⟨z, fun u hu => hz u (by omega)⟩
  obtain ⟨T, ht⟩ := stable (Fin.last n)
  obtain ⟨z, hz⟩ := ht (step T).row (Fin.le_last _)
  exact (step T).fractional ⟨z, (hz T le_rfl).symm⟩

/-- Theorem 5.19 in the form excluding an infinite sequence of nonterminal
tableau steps. An infeasible next LP already ends such a sequence. -/
theorem no_infinite_run {P : Set (Fin (n + 1) → ℝ)} (hb : Bornology.IsBounded P)
    (v : ℕ → Fin (n + 1) → ℝ) (hv : ∀ t, v t ∈ P)
    (step : ∀ t, Step (v t) (v (t + 1))) : False :=
  no_infinite_pivots hb v hv (fun t => (step t).toPivot)
    (fun t => (step t).floor_le)

end GomoryTableau

end Theorem519
