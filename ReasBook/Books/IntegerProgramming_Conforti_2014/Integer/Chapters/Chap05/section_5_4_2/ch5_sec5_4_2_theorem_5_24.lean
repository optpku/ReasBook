/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Analysis.Convex.Extreme
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap05.section_5_1_1.ch5_sec5_1_1_theorem_5_5
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap05.section_5_4_2.ch5_sec5_4_2_algorithm_5_4_2_extra_1

section Theorem524

variable {n p : ℕ} (hp : p ≤ n)
variable {StageRow RestrictedRow : ℕ → Type}
variable (execution : specialized_lift_project_execution n p StageRow RestrictedRow)

variable
    (c : Fin n → ℝ)
    (is_optimal_basic_solution_of_stage :
      ∀ k, (Fin n → ℝ) → Matrix (StageRow k) (Fin n) ℝ → (StageRow k → ℝ) →
        (Fin n → ℝ) → Prop)
    (is_optimal_original_solution : (Fin n → ℝ) → Prop)
    (is_restricted_system :
      ∀ k, Fin p → Matrix (StageRow k) (Fin n) ℝ → (StageRow k → ℝ) →
        Matrix (RestrictedRow k) (Fin n) ℝ → (RestrictedRow k → ℝ) → Prop)
    (is_optimal_basic_solution_of_auxiliary_lp :
      ∀ k, Fin p → Matrix (RestrictedRow k) (Fin n) ℝ → (RestrictedRow k → ℝ) →
        lift_project_auxiliary_solution (RestrictedRow k) → Prop)
    (is_j_cut_of_auxiliary_solution :
      ∀ k, Fin p → Matrix (RestrictedRow k) (Fin n) ℝ → (RestrictedRow k → ℝ) →
        lift_project_auxiliary_solution (RestrictedRow k) → lift_project_cut n → Prop)
    (next_stage_adds_cut :
      ∀ k, Matrix (StageRow k) (Fin n) ℝ → (StageRow k → ℝ) → lift_project_cut n →
        Matrix (StageRow (k + 1)) (Fin n) ℝ → (StageRow (k + 1) → ℝ) → Prop)

namespace specialized_lift_project_execution

/-- A specialized lift-and-project run stops at stage `k` when the current basic solution already
satisfies the binary restrictions on the first `p` coordinates. -/
def StopsAt (k : ℕ) : Prop :=
  has_binary_prefix hp (execution.basic_solution k)

/-- A specialized lift-and-project run stops exactly when its current basic solution satisfies the
binary restrictions on the first `p` coordinates. -/
@[simp] theorem stopsAt_iff
    (k : ℕ) :
    execution.StopsAt hp k ↔ has_binary_prefix hp (execution.basic_solution k) :=
  Iff.rfl

/-- The optional selected-index view is `none` exactly at the stages where the specialized
lift-and-project run stops. -/
@[simp] theorem selectedIndexOption_eq_none_iff_stopsAt
    (k : ℕ) :
    execution.selectedIndexOption hp k = none ↔ execution.StopsAt hp k := by
  simpa [StopsAt] using execution.selectedIndexOption_eq_none_iff hp k

end specialized_lift_project_execution

/-- Helper for Theorem 5.24: the nonterminal cuts that appear while the selected index is `j`. -/
def activeCutsAtIndex : Fin p → Set (lift_project_cut n)
  | j =>
      {cut : lift_project_cut n |
        ∃ k : ℕ,
          ¬ has_binary_prefix hp (execution.basic_solution k) ∧
            (execution.selected_index k, execution.generated_cut k) = (j, cut)}

/-- Helper for Theorem 5.24: the active `(selected index, generated cut)` pairs arising at
nonterminal stages. -/
def activeCutPairs : Set (Fin p × lift_project_cut n) :=
  {pair : Fin p × lift_project_cut n |
    ∃ k : ℕ,
      ¬ has_binary_prefix hp (execution.basic_solution k) ∧
        pair = (execution.selected_index k, execution.generated_cut k)}

/-- Helper for Theorem 5.24: a nonstopping stage is exactly a stage whose basic solution still
violates the binary-prefix condition. -/
theorem not_has_binary_prefix_of_not_stopsAt
    {k : ℕ} (hk : ¬ execution.StopsAt hp k) :
    ¬ has_binary_prefix hp (execution.basic_solution k) := by
  -- Unfold the stopping predicate so the contradiction hypothesis matches the active-cut API.
  simpa [specialized_lift_project_execution.StopsAt] using hk

/-- Helper for Theorem 5.24: every nonstopping stage contributes its selected index and generated
cut to the active-pair set. -/
theorem mem_activeCutPairs_of_not_stopsAt
    {k : ℕ} (hk : ¬ execution.StopsAt hp k) :
    (execution.selected_index k, execution.generated_cut k) ∈ activeCutPairs hp execution := by
  -- Package the current stage itself as the witness in the definition of `activeCutPairs`.
  refine ⟨k, not_has_binary_prefix_of_not_stopsAt (hp := hp) (execution := execution) hk, rfl⟩

/-- Helper for Theorem 5.24: the active pairs with a fixed selected index form a finite set. -/
theorem activeCutPairsAtIndexFinite
    (finite_generated_cuts_at_index :
      ∀ j : Fin p, (activeCutsAtIndex hp execution j).Finite)
    (j : Fin p) :
    (Prod.mk j '' activeCutsAtIndex hp execution j).Finite := by
  -- Package each active cut at index `j` with its fixed first coordinate.
  exact (finite_generated_cuts_at_index j).image (Prod.mk j)

/-- Helper for Theorem 5.24: the full set of active `(selected index, generated cut)` pairs is
finite because it is covered by the finite union of the fixed-index active-cut families. -/
theorem activeCutPairsFinite
    (finite_generated_cuts_at_index :
      ∀ j : Fin p, (activeCutsAtIndex hp execution j).Finite) :
    (activeCutPairs hp execution).Finite := by
  -- Cover the active-pair set by the finite union over the finitely many binary indices.
  refine Set.Finite.subset
      (s := ⋃ j : Fin p, Prod.mk j '' activeCutsAtIndex hp execution j)
      (Set.finite_iUnion fun j ↦
        activeCutPairsAtIndexFinite (hp := hp) (execution := execution)
          finite_generated_cuts_at_index j)
      ?_
  intro pair hpair
  rcases hpair with ⟨k, hk, hEq⟩
  rw [hEq]
  -- The witness stage contributes to the branch indexed by its own selected index.
  refine Set.mem_iUnion.2 ⟨execution.selected_index k, ?_⟩
  exact ⟨execution.generated_cut k, ⟨k, hk, rfl⟩, rfl⟩

/-- Helper for Theorem 5.24: if the execution never stops, the stage number injects into the
subtype of active `(selected index, generated cut)` pairs. -/
theorem nonstoppingStageToActivePair_injective
    (active_generated_cut_injective :
      ∀ ⦃k₁ k₂ : ℕ⦄,
        ¬ has_binary_prefix hp (execution.basic_solution k₁) →
        ¬ has_binary_prefix hp (execution.basic_solution k₂) →
        execution.generated_cut k₁ = execution.generated_cut k₂ →
        k₁ = k₂)
    (hnever : ∀ k : ℕ, ¬ execution.StopsAt hp k) :
    Function.Injective
      (fun k : ℕ ↦
        (⟨(execution.selected_index k, execution.generated_cut k),
          mem_activeCutPairs_of_not_stopsAt (hp := hp) (execution := execution) (hnever k)⟩ :
          {pair // pair ∈ activeCutPairs hp execution})) := by
  intro k₁ k₂ hEq
  -- Equality in the subtype first identifies the underlying active pairs.
  have hPair :
      (execution.selected_index k₁, execution.generated_cut k₁) =
        (execution.selected_index k₂, execution.generated_cut k₂) := by
    exact congrArg Subtype.val hEq
  have hk₁ :
      ¬ has_binary_prefix hp (execution.basic_solution k₁) :=
    not_has_binary_prefix_of_not_stopsAt (hp := hp) (execution := execution) (hnever k₁)
  have hk₂ :
      ¬ has_binary_prefix hp (execution.basic_solution k₂) :=
    not_has_binary_prefix_of_not_stopsAt (hp := hp) (execution := execution) (hnever k₂)
  -- Project to the second component to recover equality of generated cuts.
  have hCut : execution.generated_cut k₁ = execution.generated_cut k₂ := by
    simpa using congrArg Prod.snd hPair
  exact active_generated_cut_injective hk₁ hk₂ hCut

-- Semantic recall: `Finite.of_injective` and `Set.Finite.of_injOn` match the intended
-- finite-cut-space plus injectivity termination pattern used by the helper and main theorem.
/-- Helper for Theorem 5.24: under the stagewise algorithm clause together with the cut-separation,
active-cut injectivity, and per-index cut finiteness hypotheses used in the termination argument,
the specialized lift-and-project execution stops after finitely many iterations. -/
theorem
    specialized_lift_project_algorithm_terminates_of_cut_injective_of_finite_generated_cuts
    [execution.IsAlgorithm hp c is_optimal_basic_solution_of_stage
      is_optimal_original_solution is_restricted_system
      is_optimal_basic_solution_of_auxiliary_lp is_j_cut_of_auxiliary_solution
      next_stage_adds_cut]
    (current_solution_violates_generated_cut :
      ∀ k,
        ¬ has_binary_prefix hp (execution.basic_solution k) →
          ¬ (execution.generated_cut k).Satisfied (execution.basic_solution k))
    (active_generated_cut_injective :
      ∀ ⦃k₁ k₂ : ℕ⦄,
        ¬ has_binary_prefix hp (execution.basic_solution k₁) →
        ¬ has_binary_prefix hp (execution.basic_solution k₂) →
        execution.generated_cut k₁ = execution.generated_cut k₂ →
        k₁ = k₂)
    (finite_generated_cuts_at_index :
      ∀ j : Fin p,
        Set.Finite
          {cut : lift_project_cut n |
            ∃ k : ℕ,
              ¬ has_binary_prefix hp (execution.basic_solution k) ∧
                (execution.selected_index k, execution.generated_cut k) = (j, cut)}) :
    ∃ T : ℕ,
      execution.StopsAt hp T := by
  classical
  -- Route correction: this Lean theorem already packages the geometric source proof into
  -- finiteness of active cut families and injectivity of active generated cuts.
  have hfiniteGeneratedCutsAtIndex :
      ∀ j : Fin p, (activeCutsAtIndex hp execution j).Finite := by
    intro j
    -- Re-express the given finiteness hypothesis through the helper definition.
    simpa [activeCutsAtIndex] using finite_generated_cuts_at_index j
  by_contra hNoStop
  have hnever : ∀ k : ℕ, ¬ execution.StopsAt hp k := by
    intro k hStop
    exact hNoStop ⟨k, hStop⟩
  have hActivePairsFinite :
      (activeCutPairs hp execution).Finite :=
    activeCutPairsFinite (hp := hp) (execution := execution) hfiniteGeneratedCutsAtIndex
  let stageToActivePair :
      ℕ → {pair // pair ∈ activeCutPairs hp execution} :=
    fun k ↦
      ⟨(execution.selected_index k, execution.generated_cut k),
        mem_activeCutPairs_of_not_stopsAt (hp := hp) (execution := execution) (hnever k)⟩
  -- The nonstopping hypothesis would inject `ℕ` into the finite active-pair space.
  have hInjective : Function.Injective stageToActivePair := by
    exact nonstoppingStageToActivePair_injective (hp := hp) (execution := execution)
      active_generated_cut_injective hnever
  have hActivePairSubtypeFinite :
      Finite {pair // pair ∈ activeCutPairs hp execution} :=
    hActivePairsFinite.to_subtype
  have hImageFinite : (stageToActivePair '' (Set.univ : Set ℕ)).Finite := by
    -- The image lives inside the finite subtype of active pairs.
    refine (Set.finite_univ_iff.2 hActivePairSubtypeFinite).subset ?_
    intro pair hpair
    simp
  have hNatUnivFinite : (Set.univ : Set ℕ).Finite := by
    -- Injectivity transports finiteness of the image back to the stage set.
    refine Set.Finite.of_finite_image (s := Set.univ) (f := stageToActivePair) hImageFinite ?_
    intro k₁ _ k₂ _ hEq
    exact hInjective hEq
  exact Set.infinite_univ (α := ℕ) hNatUnivFinite

/-- Theorem 5.24. The specialized lift-and-project algorithm terminates after a finite number of
iterations for every mixed `0,1` linear program, formalized here as the existence of a terminal
stage for any specialized lift-and-project execution satisfying the textbook stagewise algorithm
clause together with the finite-cut-space and active-cut nonrepetition hypotheses used in the
termination argument. -/
theorem specialized_lift_project_algorithm_terminates
    [execution.IsAlgorithm hp c is_optimal_basic_solution_of_stage
      is_optimal_original_solution is_restricted_system
      is_optimal_basic_solution_of_auxiliary_lp is_j_cut_of_auxiliary_solution
      next_stage_adds_cut]
    (current_solution_violates_generated_cut :
      ∀ k,
        ¬ has_binary_prefix hp (execution.basic_solution k) →
          ¬ (execution.generated_cut k).Satisfied (execution.basic_solution k))
    (active_generated_cut_injective :
      ∀ ⦃k₁ k₂ : ℕ⦄,
        ¬ has_binary_prefix hp (execution.basic_solution k₁) →
        ¬ has_binary_prefix hp (execution.basic_solution k₂) →
        execution.generated_cut k₁ = execution.generated_cut k₂ →
        k₁ = k₂)
    (finite_generated_cuts_at_index :
      ∀ j : Fin p,
        Set.Finite
          {cut : lift_project_cut n |
            ∃ k : ℕ,
              ¬ has_binary_prefix hp (execution.basic_solution k) ∧
                (execution.selected_index k, execution.generated_cut k) = (j, cut)}) :
    ∃ T : ℕ,
      execution.StopsAt hp T := by
  -- The textbook statement is the abstract helper theorem specialized to the current execution.
  simpa using
    specialized_lift_project_algorithm_terminates_of_cut_injective_of_finite_generated_cuts
      (hp := hp) (execution := execution) (c := c)
      (is_optimal_basic_solution_of_stage := is_optimal_basic_solution_of_stage)
      (is_optimal_original_solution := is_optimal_original_solution)
      (is_restricted_system := is_restricted_system)
      (is_optimal_basic_solution_of_auxiliary_lp := is_optimal_basic_solution_of_auxiliary_lp)
      (is_j_cut_of_auxiliary_solution := is_j_cut_of_auxiliary_solution)
      (next_stage_adds_cut := next_stage_adds_cut)
      current_solution_violates_generated_cut active_generated_cut_injective
      finite_generated_cuts_at_index

end Theorem524

/-! The concrete proof uses lists of inequalities so that the subsystem in
Step 3 is computed from the actual history, including its row order. -/

namespace Specialized524

open scoped Matrix

variable {n p : ℕ}

abbrev Rows (n : ℕ) := List (lift_project_cut n)

def mat (L : Rows n) : Matrix (Fin L.length) (Fin n) ℝ :=
  fun i => (L.get i).coeff

def rhs (L : Rows n) : Fin L.length → ℝ := fun i => (L.get i).rhs

def region (L : Rows n) := polyhedron_le_set (mat L) (rhs L)

theorem mem_region {L : Rows n} {x : Fin n → ℝ} :
    x ∈ region L ↔ ∀ c ∈ L, lift_project_cut.Satisfied c x := by
  constructor
  · intro hx c hc
    obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hc
    exact hx i
  · intro hx i
    exact hx _ (List.get_mem L i)

def splitAt (i : Fin n) : Split (Finset.univ : Finset (Fin n)) where
  π := Pi.single i 1
  π0 := 0
  nonzero := by intro h; simpa using congrFun h i
  zero_on_continuous := by simp

@[simp] theorem splitAt_dot (i : Fin n) (x : Fin n → ℝ) :
    split_dot (splitAt i) x = x i := by
  simp [split_dot, splitAt, dotProduct, Pi.single_apply]

@[simp] theorem splitAt_zero (i : Fin n) : (splitAt i).π0 = 0 := rfl

/-- Basicness in standard form: the active columns of [Aᵀ | -Aᵀ]
are linearly independent. Zeros in a degenerate basis cause no issue. -/
def Basic (L : Rows n) (i : Fin n) (u v : Fin L.length → ℝ) : Prop :=
  (u - v) ᵥ* mat L = (fun j => ((splitAt i j : ℤ) : ℝ)) ∧
    LinearIndependent ℝ
      (fun j : Function.support (Sum.elim u v) =>
        fun k : Fin n => (Matrix.fromCols (mat L).transpose (-(mat L).transpose)) k j.1)

/-- Fixing the zero entries of a basic pair makes the equality system
injective. In particular, this uniqueness need not be postulated. -/
theorem Basic.unique {L : Rows n} {i : Fin n} {u v : Fin L.length → ℝ}
    (h : Basic L i u v) (a b : Fin L.length → ℝ)
    (he : (a - b) ᵥ* mat L = (fun j => ((splitAt i j : ℤ) : ℝ)))
    (ha : ∀ r, u r = 0 → a r = 0) (hb : ∀ r, v r = 0 → b r = 0) :
    (a,b) = (u,v) := by
  classical
  let d := Sum.elim (a-u) (b-v)
  let M := Matrix.fromCols (mat L).transpose (-(mat L).transpose)
  let S := Function.support (Sum.elim u v)
  have hz (j) (hj : j ∉ S) : d j = 0 := by
    cases j with
    | inl r =>
      have h0 : u r = 0 := by simpa [S, Function.mem_support] using hj
      simp [d, h0, ha r h0]
    | inr r =>
      have h0 : v r = 0 := by simpa [S, Function.mem_support] using hj
      simp [d, h0, hb r h0]
  have hker : (a-u) ᵥ* mat L - (b-v) ᵥ* mat L = 0 := by
    have heq := he.trans h.1.symm
    simp only [Matrix.sub_vecMul] at heq ⊢
    rw [sub_eq_zero]
    ext k
    have hcoord := congrFun heq k
    simp only [Pi.sub_apply] at hcoord ⊢
    linarith
  have hsum : ∑ j : S, d j.1 • (fun k : Fin n => M k j.1) = 0 := by
    ext k
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    have hfull : ∑ j, d j * M k j = 0 := by
      rw [Fintype.sum_sum_type]
      simpa [d, M, Matrix.vecMul, dotProduct, sub_eq_add_neg] using congrFun hker k
    have hrest : ∑ j : {j // j ∉ S}, d j.1 * M k j.1 = 0 :=
      Finset.sum_eq_zero (fun j _ => by rw [hz _ j.2, zero_mul])
    have hsp := Fintype.sum_subtype_add_sum_subtype (fun j => j ∈ S) (fun j => d j * M k j)
    rw [hrest, add_zero, hfull] at hsp
    exact hsp
  have hd (j) : d j = 0 := by
    by_cases hj : j ∈ S
    · exact Fintype.linearIndependent_iff.mp h.2 (fun r => d r.1) hsum ⟨j,hj⟩
    · exact hz j hj
  exact Prod.ext (funext fun r => sub_eq_zero.mp (hd (Sum.inl r)))
    (funext fun r => sub_eq_zero.mp (hd (Sum.inr r)))

noncomputable def objective (L : Rows n) (i : Fin n) (x : Fin n → ℝ) (u v : Fin L.length → ℝ) :=
  (u - v) ⬝ᵥ rhs L + (v ⬝ᵥ (rhs L - mat L *ᵥ x)) / x i

def halfspace (L : Rows n) (w : (Fin L.length → ℝ) × (Fin L.length → ℝ)) :
    Set (Fin n → ℝ) :=
  {y | 1 ≤ w.1 ⬝ᵥ (rhs L - mat L *ᵥ y) / ((w.1 - w.2) ⬝ᵥ rhs L) +
    w.2 ⬝ᵥ (rhs L - mat L *ᵥ y) / (1 - (w.1 - w.2) ⬝ᵥ rhs L)}

/-- Exactly (5.33) and (5.34), without assuming the cut is violated. -/
def Generates (L : Rows n) (i : Fin n) (x : Fin n → ℝ) (c : lift_project_cut n) : Prop :=
  ∃ u v : Fin L.length → ℝ, 0 ≤ u ∧ 0 ≤ v ∧ Basic L i u v ∧
    (∀ a b : Fin L.length → ℝ, 0 ≤ a → 0 ≤ b →
      (a - b) ᵥ* mat L = (fun j => ((splitAt i j : ℤ) : ℝ)) →
      objective L i x u v ≤ objective L i x a b) ∧
    {y | c.Satisfied y} = halfspace L (u, v)

/-- Basic pairs inject into their two zero patterns. -/
theorem finite_candidates (L : Rows n) (i : Fin n) :
    (halfspace L '' {w | Basic L i w.1 w.2}).Finite := by
  let pattern := fun w : (Fin L.length → ℝ) × (Fin L.length → ℝ) =>
    (({r | w.1 r = 0} : Set (Fin L.length)), ({r | w.2 r = 0} : Set (Fin L.length)))
  apply Set.Finite.image
  refine Set.Finite.of_injOn (f := pattern) (t := Set.univ)
    (fun _ _ => Set.mem_univ _) ?_ Set.finite_univ
  rintro ⟨u, v⟩ hu ⟨a, b⟩ ha he
  apply (Basic.unique hu a b ha.1 _ _).symm
  · intro r hr
    exact (Set.ext_iff.mp (congrArg Prod.fst he) r).mp hr
  · intro r hr
    exact (Set.ext_iff.mp (congrArg Prod.snd he) r).mp hr

/-- A basic optimal pair is disjoint. The dual separation result of §5.1.1
then gives strict violation at x and validity at every binary branch point. -/
theorem Generates.separates {L : Rows n} {i : Fin n} {x : Fin n → ℝ}
    {c : lift_project_cut n} (g : Generates L i x c)
    (hx : x ∈ region L) (hf : 0 < x i ∧ x i < 1)
    (hout : x ∉ split_polyhedron (mat L) (rhs L) (splitAt i)) :
    ¬ c.Satisfied x ∧ ∀ y ∈ region L, y i = 0 ∨ y i = 1 → c.Satisfied y := by
  obtain ⟨u,v,hu,hv,hb,hopt,hc⟩ := g
  have hd : (row_multiplier_pos (u-v), row_multiplier_neg (u-v)) = (u,v) := by
    apply hb.unique
    · rw [row_multiplier_pos_sub_neg_eq]; exact hb.1
    · intro r hr
      simp [row_multiplier_pos, hr, show 0 ≤ v r from hv r]
    · intro r hr
      simp [row_multiplier_neg, hr, show 0 ≤ u r from hu r]
  have hp : row_multiplier_pos (u-v) = u := congrArg Prod.fst hd
  have hn : row_multiplier_neg (u-v) = v := congrArg Prod.snd hd
  have he (y : Fin n → ℝ) : c.Satisfied y ↔
      1 ≤ split_cut_value (mat L) (rhs L) (u-v) (splitAt i).π0 y := by
    change y ∈ {z | c.Satisfied z} ↔ _
    rw [hc]
    simp [halfspace, split_cut_value, hp, hn]
  have hs : x ∈ split_strip (splitAt i) (splitAt i).π0 := by
    simpa [mem_split_strip_iff] using hf
  obtain ⟨a,b,ha,hb',hm,hlt⟩ :=
    existsStrictViolatingDualPair_of_not_memSplitPolyhedron _ _ _ hx hout
  have hl : objective L i x u v < 1 := by
    apply lt_of_le_of_lt (hopt a b ha hb' hm)
    simpa [objective] using hlt
  obtain ⟨h0,h1,hviol⟩ := strictViolation_of_strictSignedRowMultiplier
    (mat L) (rhs L) (splitAt i) hx hs hb.1 (by simpa [hn, objective] using hl)
  refine ⟨fun h => hviol.not_ge ((he x).mp h), ?_⟩
  intro y hy hbin
  apply (he y).mpr
  rcases hbin with h | h
  · exact one_le_splitCutValue_of_mem_split_branch_lower _ _ _ _ _ hb.1 h0 h1
      (mem_split_branch_lower_iff.mpr ⟨hy, by simp [h]⟩)
  · exact one_le_splitCutValue_of_mem_split_branch_upper _ _ _ _ _ hb.1 h0 h1
      (mem_split_branch_upper_iff.mpr ⟨hy, by simp [h]⟩)

/-- Data for a putative infinite nonterminal run. The step conditions below
only mention the current LP, choice of index and auxiliary problem. -/
structure Trace (n p : ℕ) where
  initial : Rows n
  x : ℕ → Fin n → ℝ
  j : ℕ → Fin p
  cut : ℕ → lift_project_cut n

namespace Trace

variable (r : Trace n p) (hp : p ≤ n)

def stage (k : ℕ) : Set (Fin n → ℝ) :=
  {x | x ∈ region r.initial ∧ ∀ t < k, (r.cut t).Satisfied x}

/-- The original rows and exactly the previous cuts with index below j. -/
def restricted (j : Fin p) : ℕ → Rows n
  | 0 => r.initial
  | k+1 => if r.j k < j then r.cut k :: restricted j k else restricted j k

theorem mem_restricted (j : Fin p) (k : ℕ) (x : Fin n → ℝ) :
    x ∈ region (r.restricted j k) ↔
      x ∈ region r.initial ∧ ∀ t < k, r.j t < j → (r.cut t).Satisfied x := by
  induction k with
  | zero => simp [restricted]
  | succ k ih =>
    rw [restricted]
    have hcons (L : Rows n) : x ∈ region (r.cut k :: L) ↔
        (r.cut k).Satisfied x ∧ x ∈ region L := by simp [mem_region]
    split <;> simp only [hcons, ih, Nat.forall_lt_succ_right] <;> tauto

def Step (k : ℕ) : Prop :=
  r.x k ∈ (r.stage k).extremePoints ℝ ∧
  is_largest_fractional_binary_index hp (r.x k) (r.j k) ∧
  Generates (r.restricted (r.j k) k) (Fin.castLE hp (r.j k)) (r.x k) (r.cut k)

private theorem binary_chord {a b u t : ℝ} (ha : 0 ≤ a ∧ a ≤ 1)
    (hb : 0 ≤ b ∧ b ≤ 1) (ht : 0 < t ∧ t < 1) (he : u = (1-t)*a + t*b)
    (hu : ¬ (0 < u ∧ u < 1)) : (a = 0 ∨ a = 1) ∧ (b = 0 ∨ b = 1) := by
  have hp : 0 < 1-t := sub_pos.mpr ht.2
  by_cases h : 0 < u
  · have hu' : 1 ≤ u := le_of_not_gt (fun h' => hu ⟨h, h'⟩)
    have he' : (1-t)*(1-a) + t*(1-b) = 0 := by
      nlinarith [mul_nonneg hp.le (sub_nonneg.mpr ha.2),
        mul_nonneg ht.1.le (sub_nonneg.mpr hb.2)]
    obtain ⟨h1,h2⟩ := (add_eq_zero_iff_of_nonneg
      (mul_nonneg hp.le (sub_nonneg.mpr ha.2))
      (mul_nonneg ht.1.le (sub_nonneg.mpr hb.2))).mp he'
    exact ⟨Or.inr (sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left hp.ne')).symm,
      Or.inr (sub_eq_zero.mp ((mul_eq_zero.mp h2).resolve_left ht.1.ne')).symm⟩
  · have he' : (1-t)*a + t*b = 0 := le_antisymm (by linarith)
      (add_nonneg (mul_nonneg hp.le ha.1) (mul_nonneg ht.1.le hb.1))
    obtain ⟨h1,h2⟩ := (add_eq_zero_iff_of_nonneg
      (mul_nonneg hp.le ha.1) (mul_nonneg ht.1.le hb.1)).mp he'
    exact ⟨Or.inl ((mul_eq_zero.mp h1).resolve_left hp.ne'),
      Or.inl ((mul_eq_zero.mp h2).resolve_left ht.1.ne')⟩

/-- A branch point in the restricted system with binary suffix satisfies
all missing older cuts, in chronological order. -/
private theorem extend_suffix {k : ℕ}
    (old : ∀ t < k, ∀ y ∈ region (r.restricted (r.j t) t),
      y (Fin.castLE hp (r.j t)) = 0 ∨ y (Fin.castLE hp (r.j t)) = 1 →
        (r.cut t).Satisfied y)
    {y : Fin n → ℝ} (hy : y ∈ region (r.restricted (r.j k) k))
    (hs : ∀ l ≥ r.j k, y (Fin.castLE hp l) = 0 ∨ y (Fin.castLE hp l) = 1) :
    y ∈ r.stage k := by
  obtain ⟨hinit,hearly⟩ := (r.mem_restricted _ _ _).mp hy
  refine ⟨hinit, ?_⟩
  intro t ht
  induction t using Nat.strong_induction_on with
  | h t ih =>
    rcases lt_or_ge (r.j t) (r.j k) with hl | hl
    · exact hearly t ht hl
    apply old t ht y _ (hs _ hl)
    exact (r.mem_restricted _ _ _).mpr ⟨hinit, fun u hu _ => ih u hu (hu.trans ht)⟩

/-- A decomposition in the restricted split hull would give a nontrivial
decomposition of the basic point in the full stage. -/
theorem separates
    (box : ∀ y ∈ region r.initial, ∀ l : Fin p,
      0 ≤ y (Fin.castLE hp l) ∧ y (Fin.castLE hp l) ≤ 1)
    (steps : ∀ k, r.Step hp k) (k : ℕ) :
    ¬ (r.cut k).Satisfied (r.x k) ∧
    ∀ y ∈ region (r.restricted (r.j k) k),
      y (Fin.castLE hp (r.j k)) = 0 ∨ y (Fin.castLE hp (r.j k)) = 1 →
        (r.cut k).Satisfied y := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    obtain ⟨hv,⟨hf,hmax⟩,hg⟩ := steps k
    let i := Fin.castLE hp (r.j k)
    let L := r.restricted (r.j k) k
    have hxr : r.x k ∈ region L :=
      (r.mem_restricted _ _ _).mpr ⟨hv.1.1, fun t ht _ => hv.1.2 t ht⟩
    apply hg.separates hxr hf
    intro hin
    have hs : r.x k ∈ split_strip (splitAt i) (splitAt i).π0 := by
      simpa [mem_split_strip_iff] using (show 0 < r.x k i ∧ r.x k i < 1 from hf)
    obtain ⟨y,z,hy,h0,hz,h1,he⟩ := existsBoundaryBranchPair_of_memSplitPolyhedron_strip
      (mat L) (rhs L) (splitAt i) (r.x k) hs hin
    simp only [splitAt_zero, Int.cast_zero, zero_add, sub_zero, splitAt_dot] at h0 h1 he
    have hyL : y ∈ region L := (mem_split_branch_lower_iff.mp hy).1
    have hzL : z ∈ region L := (mem_split_branch_upper_iff.mp hz).1
    have htail (l : Fin p) (hl : r.j k < l) :
        (y (Fin.castLE hp l) = 0 ∨ y (Fin.castLE hp l) = 1) ∧
        (z (Fin.castLE hp l) = 0 ∨ z (Fin.castLE hp l) = 1) :=
      binary_chord (box y ((r.mem_restricted _ _ _).mp hyL).1 l)
        (box z ((r.mem_restricted _ _ _).mp hzL).1 l) hf (congrFun he (Fin.castLE hp l))
        (hmax l hl)
    have hy' : y ∈ r.stage k := by
      apply r.extend_suffix hp (fun t ht => (ih t ht).2) hyL
      intro l hl
      rcases hl.eq_or_lt with h | h
      · subst l; exact Or.inl h0
      · exact (htail l h).1
    have hz' : z ∈ r.stage k := by
      apply r.extend_suffix hp (fun t ht => (ih t ht).2) hzL
      intro l hl
      rcases hl.eq_or_lt with h | h
      · subst l; exact Or.inr h1
      · exact (htail l h).2
    have heq := hv.2 hy' hz' ⟨1 - r.x k i, r.x k i, sub_pos.mpr hf.2, hf.1,
      by ring, he.symm⟩
    exact hf.1.ne ((h0.symm.trans (congrFun heq i)))

/-- Theorem 5.24. At each index, after the lower-index subsystems have
stopped changing, only finitely many auxiliary bases remain. -/
theorem no_infinite_run
    (box : ∀ y ∈ region r.initial, ∀ l : Fin p,
      0 ≤ y (Fin.castLE hp l) ∧ y (Fin.castLE hp l) ≤ 1)
    (steps : ∀ k, r.Step hp k) : False := by
  let H := fun t => {y | (r.cut t).Satisfied y}
  have hne {a b : ℕ} (h : a < b) : H a ≠ H b := by
    intro he
    have hmem : r.x b ∈ H a := (steps b).1.1.2 a h
    rw [he] at hmem
    exact (r.separates hp box steps b).1 hmem
  have hinj : Function.Injective H := by
    intro a b he
    rcases lt_trichotomy a b with h | h | h
    · exact (hne h he).elim
    · exact h
    · exact (hne h he.symm).elim
  have hfinite (j : Fin p) : {k | r.j k = j}.Finite := by
    induction j using WellFoundedLT.induction with
    | ind j ih =>
      have hlow : {t | r.j t < j}.Finite := by
        apply ((Set.finite_Iio j).biUnion
          (t := fun i => {k | r.j k = i}) (fun i hi => ih i hi)).subset
        intro t ht
        exact Set.mem_iUnion.mpr ⟨r.j t, Set.mem_iUnion.mpr ⟨ht, rfl⟩⟩
      obtain ⟨T, hT⟩ := hlow.bddAbove
      let L := r.restricted j (T+1)
      have hfixed (k : ℕ) (hk : T+1 ≤ k) : r.restricted j k = L := by
        induction k, hk using Nat.le_induction with
        | base => rfl
        | succ k hk ihk =>
          have hg : ¬ r.j k < j := fun h => (not_le.mpr hk) (hT h)
          rw [restricted, if_neg hg, ihk]
      have htail : {k | r.j k = j ∧ T+1 ≤ k}.Finite := by
        refine Set.Finite.of_injOn (f := H) ?_ hinj.injOn
          (finite_candidates L (Fin.castLE hp j))
        rintro k ⟨hj,hk⟩
        have hg := (steps k).2.2
        rw [hj, hfixed k hk] at hg
        obtain ⟨u,v,_,_,hb,_,hc⟩ := hg
        exact ⟨(u,v), hb, hc.symm⟩
      refine ((Set.finite_Iio (T+1)).union htail).subset ?_
      intro k hk
      rcases lt_or_ge k (T+1) with h | h
      · exact Or.inl h
      · exact Or.inr ⟨hk,h⟩
  apply Set.infinite_univ (α := ℕ)
  exact (Set.finite_iUnion hfinite).subset
    (fun k _ => Set.mem_iUnion.mpr ⟨r.j k, rfl⟩)

/-- In a stage-indexed execution using the prescribed vertex and cut
rules whenever the binary test fails, the test succeeds at a finite stage. -/
theorem terminates
    (box : ∀ y ∈ region r.initial, ∀ l : Fin p,
      0 ≤ y (Fin.castLE hp l) ∧ y (Fin.castLE hp l) ≤ 1)
    (steps : ∀ k, ¬ has_binary_prefix hp (r.x k) → r.Step hp k) :
    ∃ k, has_binary_prefix hp (r.x k) := by
  by_contra! h
  exact r.no_infinite_run hp box (fun k => steps k (h k))

end Trace

end Specialized524
