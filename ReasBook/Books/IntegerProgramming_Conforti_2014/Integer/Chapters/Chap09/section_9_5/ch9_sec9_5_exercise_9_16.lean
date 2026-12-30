/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import Mathlib
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap03.section_3_1.ch3_sec3_1_theorem_3_1
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Data.Nat.Dist
import Mathlib.Data.Matrix.Mul

-- Declarations for this item will be appended below by the statement pipeline.

open scoped BigOperators

-- Domain-style sampling for this file:
-- * primary domain: SOS2 branching for piecewise-linear approximations in branch-and-bound
-- * sampled owner abstractions:
--   - mathlib's `stdSimplex`, the canonical owner for nonnegative breakpoint weights summing to `1`
--   - the local `BreakpointApproximation`, which should own the interpolated point/value API
--     instead of exposing duplicate standalone wrappers
--   - the Chapter 9 branch-node namespace pattern from `SingleIntegerBranchNode` and
--     `SymmetricTspBranchNode`, where child-node constructions live on the node owner
-- * source/core/bridge triage:
--   - the SOS2 separation statements and the separable approximation node are source-facing
--   - `stdSimplex ℝ (Fin (K + 2))` is the core/canonical owner for breakpoint-weight feasibility
--   - interpolated-point/objective and child-node constructors are bridge/view API derived from
--     those source-facing owners
-- * primitive data: the breakpoint family, sampled values, SOS2 adjacency predicate, and node
--   branch list
-- * derived API: breakpoint interpolation, node reconstruction/objective/feasibility, and child
--   node constructors

section Exercise916

/-- Explicit breakpoint data `l = s₀ < s₁ < ... < s_{K+1} = u` together with the sampled values
`f(s_k)` used for the piecewise-linear approximation in Exercise 9.16. -/
structure BreakpointApproximation (K : ℕ) where
  breakpoints : Fin (K + 2) → ℝ
  values : Fin (K + 2) → ℝ
  strictMono : StrictMono breakpoints

namespace BreakpointApproximation

/-- The lower endpoint `l = s₀` of the breakpoint family. -/
def lower {K : ℕ} (data : BreakpointApproximation K) : ℝ :=
  data.breakpoints 0

/-- The upper endpoint `u = s_{K+1}` of the breakpoint family. -/
def upper {K : ℕ} (data : BreakpointApproximation K) : ℝ :=
  data.breakpoints (Fin.last (K + 1))

/-- The interpolated `x`-value recovered from the breakpoint convex combination `lam`. -/
def interpolatedPoint {K : ℕ} (data : BreakpointApproximation K) (lam : Fin (K + 2) → ℝ) : ℝ :=
  ∑ k, lam k * data.breakpoints k

/-- The interpolated objective value `g(x) = ∑ k λ_k f(s_k)` attached to the breakpoint weights
`lam`. -/
def interpolatedValue {K : ℕ} (data : BreakpointApproximation K) (lam : Fin (K + 2) → ℝ) : ℝ :=
  ∑ k, lam k * data.values k

end BreakpointApproximation

/-- `sos2_weights lam` means that any two positive weights occur at breakpoint indices of distance
at most `1`, so at most two adjacent `λ_k` can be positive. -/
def sos2_weights {K : ℕ} (lam : Fin (K + 2) → ℝ) : Prop :=
  ∀ ⦃i j : Fin (K + 2)⦄, 0 < lam i → 0 < lam j → Nat.dist i.1 j.1 ≤ 1

/-- For the interior breakpoint indexed by `p.succ`, this is the sum of all breakpoint weights
strictly to its left. The source notation is `∑_{k=1}^{p-1} λ_k = 0`, written in zero-based
`Fin` indexing. -/
def sos2_left_mass {K : ℕ} (p : Fin K) (lam : Fin (K + 2) → ℝ) : ℝ :=
  ∑ k, if k.1 < p.1.succ then lam k else 0

/-- For the interior breakpoint indexed by `p.succ`, this is the sum of all breakpoint weights
strictly to its right. The source notation is `∑_{k=p+1}^{n} λ_k = 0`, written in zero-based
`Fin` indexing. -/
def sos2_right_mass {K : ℕ} (p : Fin K) (lam : Fin (K + 2) → ℝ) : ℝ :=
  ∑ k, if p.1.succ < k.1 then lam k else 0

/-- The disjunctive separation obtained by branching at the interior breakpoint indexed by
`p.succ`: either all mass strictly to the left is zero or all mass strictly to the right is zero. -/
def sos2_branch_separation {K : ℕ} (p : Fin K) (lam : Fin (K + 2) → ℝ) : Prop :=
  sos2_left_mass p lam = 0 ∨ sos2_right_mass p lam = 0

/-- Helper for Exercise 9.16: indices strictly on opposite sides of the pivot `p.1.succ` differ
by at least `2`, so they cannot both support positive SOS2 weights. -/
lemma dist_ge_two_of_left_right_of_pivot
    {K : ℕ} (p : Fin K) (i j : Fin (K + 2))
    (hi : i.1 < p.1.succ) (hj : p.1.succ < j.1) :
    2 ≤ Nat.dist i.1 j.1 := by
  -- Rewrite the distance using the left-to-right order determined by the pivot inequalities.
  rw [Nat.dist_eq_sub_of_le (Nat.le_of_lt (lt_trans hi hj))]
  omega

/-- Helper for Exercise 9.16: once one breakpoint weight is positive strictly to the left of the
pivot, the SOS2 adjacency rule forces every strictly right weight to vanish, so the right-side
mass is zero. -/
lemma sos2_right_mass_eq_zero_of_left_positive
    {K : ℕ} (lam : Fin (K + 2) → ℝ)
    (hlam : lam ∈ stdSimplex ℝ (Fin (K + 2)))
    (hsos2 : sos2_weights lam) (p : Fin K) (i : Fin (K + 2))
    (hi : i.1 < p.1.succ) (hi_pos : 0 < lam i) :
    sos2_right_mass p lam = 0 := by
  have hzero : ∀ k : Fin (K + 2), p.1.succ < k.1 → lam k = 0 := by
    intro k hk
    have hnot_pos : ¬ 0 < lam k := by
      intro hk_pos
      -- Positive weights on both sides of the pivot would be too far apart for an SOS2 vector.
      have hdist_ge : 2 ≤ Nat.dist i.1 k.1 :=
        dist_ge_two_of_left_right_of_pivot p i k hi hk
      have hdist_le : Nat.dist i.1 k.1 ≤ 1 := hsos2 hi_pos hk_pos
      have : 2 ≤ 1 := le_trans hdist_ge hdist_le
      omega
    exact le_antisymm (le_of_not_gt hnot_pos) (hlam.1 k)
  -- Collapse the guarded sum by proving that every strictly right term is zero.
  unfold sos2_right_mass
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  by_cases hk : p.1.succ < k.1
  · simp [hk, hzero k hk]
  · simp [hk]

/-- Helper for Exercise 9.16: if no breakpoint weight is positive strictly to the left of the
pivot, then nonnegativity forces all left-side weights to vanish, so the left-side mass is zero. -/
lemma sos2_left_mass_eq_zero_of_no_left_positive
    {K : ℕ} (lam : Fin (K + 2) → ℝ)
    (hlam : lam ∈ stdSimplex ℝ (Fin (K + 2))) (p : Fin K)
    (hno_left : ∀ i : Fin (K + 2), i.1 < p.1.succ → ¬ 0 < lam i) :
    sos2_left_mass p lam = 0 := by
  have hzero : ∀ i : Fin (K + 2), i.1 < p.1.succ → lam i = 0 := by
    intro i hi
    -- On the left of the pivot, nonnegativity plus `¬ 0 < lam i` gives `lam i = 0`.
    exact le_antisymm (le_of_not_gt (hno_left i hi)) (hlam.1 i)
  -- Collapse the guarded sum by proving that every strictly left term is zero.
  unfold sos2_left_mass
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  by_cases hk : k.1 < p.1.succ
  · simp [hk, hzero k hk]
  · simp [hk]

/-- Exercise 9.16 (1). For SOS2 breakpoint weights, every interior breakpoint yields a valid
branching disjunction: all positive mass lies on or to the left of that breakpoint, or all
positive mass lies on or to the right of it. -/
theorem exercise_9_16_valid_sos2_separation
    {K : ℕ} (lam : Fin (K + 2) → ℝ)
    (hlam : lam ∈ stdSimplex ℝ (Fin (K + 2)))
    (hsos2 : sos2_weights lam)
    (p : Fin K) :
    sos2_branch_separation p lam := by
  by_cases hleft_pos : ∃ i : Fin (K + 2), i.1 < p.1.succ ∧ 0 < lam i
  · rcases hleft_pos with ⟨i, hi, hi_pos⟩
    -- A positive left weight forces the entire right side to vanish.
    exact Or.inr (sos2_right_mass_eq_zero_of_left_positive lam hlam hsos2 p i hi hi_pos)
  · -- Otherwise every strictly left weight is nonpositive, hence zero by simplex nonnegativity.
    have hno_left : ∀ i : Fin (K + 2), i.1 < p.1.succ → ¬ 0 < lam i := by
      intro i hi hi_pos
      exact hleft_pos ⟨i, hi, hi_pos⟩
    exact Or.inl (sos2_left_mass_eq_zero_of_no_left_positive lam hlam p hno_left)

/-- The chosen side of an SOS2 branching disjunction. -/
inductive SOS2BranchSide where
  | left
  | right

/-- A branch choice for one coordinate of the separable nonlinear program, obtained by selecting
an interior breakpoint and deciding whether to keep only the left or only the right side of the
SOS2 disjunction. -/
structure SOS2BranchChoice {n : ℕ} (K : Fin n → ℕ) where
  coordinate : Fin n
  pivot : Fin (K coordinate)
  side : SOS2BranchSide

namespace SOS2BranchChoice

/-- The branch choice that keeps only the left side of the SOS2 disjunction at `(j, p)`. -/
def left {n : ℕ} {K : Fin n → ℕ} (j : Fin n) (p : Fin (K j)) : SOS2BranchChoice K where
  coordinate := j
  pivot := p
  side := .left

/-- The branch choice that keeps only the right side of the SOS2 disjunction at `(j, p)`. -/
def right {n : ℕ} {K : Fin n → ℕ} (j : Fin n) (p : Fin (K j)) : SOS2BranchChoice K where
  coordinate := j
  pivot := p
  side := .right

/-- A branch choice holds for `lam` when the weights on the excluded side of the chosen interior
breakpoint sum to zero. -/
def holds {n : ℕ} {K : Fin n → ℕ}
    (choice : SOS2BranchChoice K) (lam : (j : Fin n) → Fin (K j + 2) → ℝ) : Prop :=
  match choice.side with
  | .left => sos2_right_mass choice.pivot (lam choice.coordinate) = 0
  | .right => sos2_left_mass choice.pivot (lam choice.coordinate) = 0

@[simp] theorem holds_left {n : ℕ} {K : Fin n → ℕ} (j : Fin n) (p : Fin (K j))
    (lam : (i : Fin n) → Fin (K i + 2) → ℝ) :
    (left j p).holds lam ↔ sos2_right_mass p (lam j) = 0 := by
  rfl

@[simp] theorem holds_right {n : ℕ} {K : Fin n → ℕ} (j : Fin n) (p : Fin (K j))
    (lam : (i : Fin n) → Fin (K i + 2) → ℝ) :
    (right j p).holds lam ↔ sos2_left_mass p (lam j) = 0 := by
  rfl

end SOS2BranchChoice

/-- A branch-and-bound node for the piecewise-linear approximation of a separable nonlinear
program `max ∑ j f_j(x_j)` subject to `A x ≤ b` and `l ≤ x ≤ u`. The active branch list records
the SOS2 disjunction sides imposed so far. -/
structure SeparableNonlinearApproximationNode (m n : ℕ) (K : Fin n → ℕ) where
  A : Matrix (Fin m) (Fin n) ℝ
  b : Fin m → ℝ
  lower : Fin n → ℝ
  upper : Fin n → ℝ
  approximation : (j : Fin n) → BreakpointApproximation (K j)
  activeBranches : List (SOS2BranchChoice K)
  approximation_bounds :
    ∀ j, (approximation j).lower = lower j ∧ (approximation j).upper = upper j

namespace SeparableNonlinearApproximationNode

/-- The vector `x` reconstructed from the current breakpoint weights of every coordinate. -/
def reconstructedPoint
    {m n : ℕ} {K : Fin n → ℕ} (node : SeparableNonlinearApproximationNode m n K)
    (lam : (j : Fin n) → Fin (K j + 2) → ℝ) : Fin n → ℝ :=
  fun j ↦ (node.approximation j).interpolatedPoint (lam j)

/-- The separable piecewise-linear objective value attached to the current breakpoint weights. -/
def approximateObjective
    {m n : ℕ} {K : Fin n → ℕ} (node : SeparableNonlinearApproximationNode m n K)
    (lam : (j : Fin n) → Fin (K j + 2) → ℝ) : ℝ :=
  ∑ j, (node.approximation j).interpolatedValue (lam j)

/-- The active branching disjunctions of a node are satisfied by `lam` when each stored branch
choice holds for the corresponding coordinate weights. -/
def branchConstraintsSatisfied
    {m n : ℕ} {K : Fin n → ℕ} (node : SeparableNonlinearApproximationNode m n K)
    (lam : (j : Fin n) → Fin (K j + 2) → ℝ) : Prop :=
  ∀ choice ∈ node.activeBranches, choice.holds lam

/-- The LP relaxation at a branch-and-bound node is feasible when each coordinate uses convex
breakpoint weights, the reconstructed point satisfies `A x ≤ b` and `l ≤ x ≤ u`, and all active
SOS2 branch choices hold. -/
def relaxationFeasible
    {m n : ℕ} {K : Fin n → ℕ} (node : SeparableNonlinearApproximationNode m n K)
    (lam : (j : Fin n) → Fin (K j + 2) → ℝ) : Prop :=
  (∀ j, lam j ∈ stdSimplex ℝ (Fin (K j + 2))) ∧
    (∀ i, (node.A.mulVec (node.reconstructedPoint lam)) i ≤ node.b i) ∧
    (∀ j,
      node.lower j ≤ (node.reconstructedPoint lam) j ∧
        (node.reconstructedPoint lam) j ≤ node.upper j) ∧
    node.branchConstraintsSatisfied lam

/-- The child node obtained by adding the left side of the chosen SOS2 branching disjunction. -/
def leftChild
    {m n : ℕ} {K : Fin n → ℕ} (node : SeparableNonlinearApproximationNode m n K)
    (j : Fin n) (p : Fin (K j)) :
    SeparableNonlinearApproximationNode m n K :=
  { node with activeBranches := SOS2BranchChoice.left j p :: node.activeBranches }

/-- The child node obtained by adding the right side of the chosen SOS2 branching disjunction. -/
def rightChild
    {m n : ℕ} {K : Fin n → ℕ} (node : SeparableNonlinearApproximationNode m n K)
    (j : Fin n) (p : Fin (K j)) :
    SeparableNonlinearApproximationNode m n K :=
  { node with activeBranches := SOS2BranchChoice.right j p :: node.activeBranches }

/-- Exercise 9.16 (2). Branching on coordinate `j` at the interior breakpoint `p` replaces a
node by the two child nodes obtained by adding the left and right sides of the SOS2 separation. -/
def branchChildren
    {m n : ℕ} {K : Fin n → ℕ} (node : SeparableNonlinearApproximationNode m n K)
    (j : Fin n) (p : Fin (K j)) :
    SeparableNonlinearApproximationNode m n K × SeparableNonlinearApproximationNode m n K :=
  (node.leftChild j p, node.rightChild j p)

@[simp] theorem branchConstraintsSatisfied_leftChild
    {m n : ℕ} {K : Fin n → ℕ} (node : SeparableNonlinearApproximationNode m n K)
    (j : Fin n) (p : Fin (K j)) (lam : (i : Fin n) → Fin (K i + 2) → ℝ) :
    (node.leftChild j p).branchConstraintsSatisfied lam ↔
      (SOS2BranchChoice.left j p).holds lam ∧ node.branchConstraintsSatisfied lam := by
  simp [leftChild, branchConstraintsSatisfied]

@[simp] theorem branchConstraintsSatisfied_rightChild
    {m n : ℕ} {K : Fin n → ℕ} (node : SeparableNonlinearApproximationNode m n K)
    (j : Fin n) (p : Fin (K j)) (lam : (i : Fin n) → Fin (K i + 2) → ℝ) :
    (node.rightChild j p).branchConstraintsSatisfied lam ↔
      (SOS2BranchChoice.right j p).holds lam ∧ node.branchConstraintsSatisfied lam := by
  simp [rightChild, branchConstraintsSatisfied]

end SeparableNonlinearApproximationNode

/-- Any SOS2-feasible solution at a parent node satisfies the branch constraints of at least one
of the two child nodes created by branching on a chosen coordinate and interior breakpoint. -/
theorem exercise_9_16_branch_and_bound_children_spec
    {m n : ℕ} {K : Fin n → ℕ} (node : SeparableNonlinearApproximationNode m n K)
    (j : Fin n) (p : Fin (K j))
    (lam : (i : Fin n) → Fin (K i + 2) → ℝ)
    (hbranch : node.branchConstraintsSatisfied lam)
    (hweight : lam j ∈ stdSimplex ℝ (Fin (K j + 2)))
    (hsos2 : sos2_weights (lam j)) :
    (node.leftChild j p).branchConstraintsSatisfied lam ∨
      (node.rightChild j p).branchConstraintsSatisfied lam := by
  -- Branch on the coordinate-level SOS2 disjunction and send each side to the matching child.
  rcases exercise_9_16_valid_sos2_separation (lam := lam j) hweight hsos2 p with hleft | hright
  · right
    rw [SeparableNonlinearApproximationNode.branchConstraintsSatisfied_rightChild]
    constructor
    · simpa using hleft
    · exact hbranch
  · left
    rw [SeparableNonlinearApproximationNode.branchConstraintsSatisfied_leftChild]
    constructor
    · simpa using hright
    · exact hbranch

end Exercise916

namespace SeparableNonlinearApproximationNode
variable {m n : ℕ} {K : Fin n → ℕ}
abbrev Weights (K : Fin n → ℕ) := (j : Fin n) → Fin (K j + 2) → ℝ
abbrev Pivot (K : Fin n → ℕ) := Σ j, Fin (K j)

theorem all_pivots {k : ℕ} {w : Fin (k+2) → ℝ} (hw : w ∈ stdSimplex ℝ _) :
    (∀ p : Fin k, sos2_branch_separation p w) ↔ sos2_weights w := by
  refine ⟨?_, fun h => exercise_9_16_valid_sos2_separation w hw h⟩
  intro h
  have close (i j : Fin (k+2)) (hi : 0 < w i) (hj : 0 < w j) : j.val ≤ i.val+1 := by
    by_contra! he
    let p : Fin k := ⟨i.val,by omega⟩
    rcases h p with hl|hr
    · have hp : 0 < sos2_left_mass p w := by
        apply Finset.sum_pos' (fun a _ => by split; exact hw.1 _; exact le_rfl)
        exact ⟨i,Finset.mem_univ _,by simpa [p] using hi⟩
      exact hp.ne hl.symm
    · have hp : 0 < sos2_right_mass p w := by
        apply Finset.sum_pos' (fun a _ => by split; exact hw.1 _; exact le_rfl)
        exact ⟨j,Finset.mem_univ _,by simpa [p,he] using hj⟩
      exact hp.ne hr.symm
  intro i j hi hj
  have := close i j hi hj
  have := close j i hj hi
  unfold Nat.dist
  omega

open Classical in
/-- Feasibility search at an objective cutoff. At every node discard
the subtree if even the linear relaxation misses the cutoff. -/
noncomputable def search (cut : ℝ) : List (Pivot K) →
    SeparableNonlinearApproximationNode m n K → Set (Weights K)
  | [], u => {w | u.relaxationFeasible w ∧ cut ≤ u.approximateObjective w}
  | p :: ps, u =>
    if ∃ w, u.relaxationFeasible w ∧ cut ≤ u.approximateObjective w then
      search cut ps (u.leftChild p.1 p.2) ∪ search cut ps (u.rightChild p.1 p.2)
    else ∅

theorem search_spec (u : SeparableNonlinearApproximationNode m n K) (cut : ℝ)
    (ps : List (Pivot K)) (w : Weights K) :
    w ∈ search cut ps u ↔ u.relaxationFeasible w ∧ cut ≤ u.approximateObjective w ∧
      ∀ p ∈ ps, sos2_branch_separation p.2 (w p.1) := by
  classical
  induction ps generalizing u with
  | nil => simp [search]
  | cons p ps ih =>
    rw [search]
    split
    · rw [Set.mem_union,ih,ih]
      simp only [List.forall_mem_cons,relaxationFeasible,branchConstraintsSatisfied_leftChild,
        branchConstraintsSatisfied_rightChild,SOS2BranchChoice.holds_left,
        SOS2BranchChoice.holds_right,sos2_branch_separation]
      simp only [leftChild,rightChild,reconstructedPoint,approximateObjective]
      tauto
    · rename_i h
      exact iff_of_false (Set.notMem_empty _) (fun hw => h ⟨w,hw.1,hw.2.1⟩)

def feasible (u : SeparableNonlinearApproximationNode m n K) : Set (Weights K) :=
  {w | u.relaxationFeasible w ∧ ∀ i, sos2_weights (w i)}

theorem full_search (u : SeparableNonlinearApproximationNode m n K) (cut : ℝ) (w : Weights K) :
    w ∈ search cut Finset.univ.toList u ↔ w ∈ u.feasible ∧ cut ≤ u.approximateObjective w := by
  rw [search_spec]
  constructor
  · rintro ⟨hr,hc,hs⟩
    exact ⟨⟨hr,fun i => (all_pivots (hr.1 i)).mp (fun p => hs ⟨i,p⟩ (by simp))⟩,hc⟩
  · rintro ⟨⟨hr,hs⟩,hc⟩
    exact ⟨hr,hc,fun p _ => (all_pivots (hr.1 p.1)).mpr (hs p.1) p.2⟩

theorem compact_feasible (u : SeparableNonlinearApproximationNode m n K) :
    IsCompact u.feasible := by
  have base : IsCompact {w : Weights K | ∀ j, w j ∈ stdSimplex ℝ _} := by
    simpa only [Set.pi, Set.mem_univ,forall_const] using
      (isCompact_univ_pi (fun i : Fin n => isCompact_stdSimplex ℝ (Fin (K i+2))))
  have hx : Continuous u.reconstructedPoint := by
    unfold reconstructedPoint BreakpointApproximation.interpolatedPoint
    fun_prop
  have hb (p : SOS2BranchChoice K) : IsClosed {w : Weights K | p.holds w} := by
    unfold SOS2BranchChoice.holds
    cases p.side <;> simp only [sos2_left_mass,sos2_right_mass]
    all_goals
      apply isClosed_eq _ continuous_const
      apply continuous_finsetSum
      intro k _
      split <;> fun_prop
  have hs (i : Fin n) : IsClosed {w : Weights K | sos2_weights (w i)} := by
    have e : {w : Weights K | sos2_weights (w i)} =
        ⋂ a, ⋂ b, {w : Weights K | w i a ≤ 0 ∨ w i b ≤ 0 ∨ Nat.dist a.val b.val ≤ 1} := by
      ext w
      simp only [Set.mem_setOf_eq,Set.mem_iInter,sos2_weights]
      grind
    rw [e]
    refine isClosed_iInter fun a => isClosed_iInter fun b => ?_
    simp only [Set.setOf_or]
    exact (isClosed_le (by fun_prop) continuous_const).union
      ((isClosed_le (by fun_prop) continuous_const).union isClosed_const)
  apply base.of_isClosed_subset _ (fun _ h => h.1.1)
  unfold feasible relaxationFeasible
  rw [Set.setOf_and]
  apply IsClosed.inter
  · rw [Set.setOf_and]
    apply base.isClosed.inter
    rw [Set.setOf_and]
    apply IsClosed.inter
    · rw [Set.setOf_forall]
      refine isClosed_iInter fun i => isClosed_le ?_ continuous_const
      simp only [Matrix.mulVec,dotProduct]
      fun_prop
    · rw [Set.setOf_and]
      apply IsClosed.inter
      · rw [Set.setOf_forall]
        refine isClosed_iInter fun j => ?_
        rw [Set.setOf_and]
        exact (isClosed_le continuous_const (by fun_prop)).inter (isClosed_le (by fun_prop) continuous_const)
      · simp only [branchConstraintsSatisfied,Set.setOf_forall]
        exact isClosed_iInter fun p => isClosed_iInter fun _ => hb p
  · rw [Set.setOf_forall]
    exact isClosed_iInter hs

theorem optimal_interpolation (u : SeparableNonlinearApproximationNode m n K)
    (hne : u.feasible.Nonempty) :
    ∃ w ∈ u.feasible, (∀ v ∈ u.feasible, u.approximateObjective v ≤ u.approximateObjective w) ∧
      ∀ cut ≤ u.approximateObjective w, w ∈ search cut Finset.univ.toList u := by
  have hc : Continuous u.approximateObjective := by
    unfold approximateObjective BreakpointApproximation.interpolatedValue
    fun_prop
  obtain ⟨w,hw,hm⟩ := u.compact_feasible.exists_isMaxOn hne hc.continuousOn
  exact ⟨w,hw,fun _ h => hm h,fun cut h => (full_search u cut w).mpr ⟨hw,h⟩⟩

end SeparableNonlinearApproximationNode

theorem BreakpointApproximation.represent {k : ℕ} (d : BreakpointApproximation k) (x : ℝ)
    (hx : d.lower ≤ x ∧ x ≤ d.upper) :
    ∃ w ∈ stdSimplex ℝ (Fin (k+2)), sos2_weights w ∧ d.interpolatedPoint w = x := by
  let s := Finset.univ.filter fun i : Fin (k+1) => d.breakpoints i.castSucc ≤ x
  have hs : s.Nonempty := ⟨0,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hx.1⟩⟩
  let p := s.max' hs
  let a := p.castSucc
  let b := p.succ
  have ha : d.breakpoints a ≤ x := (Finset.mem_filter.mp (s.max'_mem hs)).2
  have hb : x ≤ d.breakpoints b := by
    by_cases h : p.val = k
    · have he : b = Fin.last (k+1) := Fin.ext (by simp [b,h])
      rw [he]; exact hx.2
    · by_contra! hz
      let q : Fin (k+1) := ⟨p.val+1,by omega⟩
      have hq : q ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hz.le⟩
      have : q ≤ p := Finset.le_max' _ _ hq
      exact (show p < q from Nat.lt_succ_self _).not_ge this
  have hpos := sub_pos.mpr (d.strictMono (show a < b from Fin.castSucc_lt_succ))
  let t := (x-d.breakpoints a)/(d.breakpoints b-d.breakpoints a)
  have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr ha) hpos.le
  have hu : t ≤ 1 := (div_le_iff₀ hpos).mpr (by linarith)
  let w := fun i => (if i = a then 1-t else 0) + (if i = b then t else 0)
  have supp (i) (hi : 0 < w i) : i = a ∨ i = b := by
    by_contra! h
    simp [w,h.1,h.2] at hi
  refine ⟨w,⟨?_,?_⟩,?_,?_⟩
  · intro i
    unfold w
    split_ifs <;> linarith
  · simp [w,Finset.sum_add_distrib]
  · intro i j hi hj
    rcases supp i hi with rfl|rfl <;> rcases supp j hj with rfl|rfl <;>
      simp [Nat.dist,a,b]
  · simp [interpolatedPoint,w,add_mul,ite_mul,Finset.sum_add_distrib]
    have he : t * (d.breakpoints b-d.breakpoints a) = x-d.breakpoints a :=
      div_mul_cancel₀ _ hpos.ne'
    linarith

namespace SeparableNonlinearApproximationNode
variable {m n : ℕ} {K : Fin n → ℕ}

def original (u : SeparableNonlinearApproximationNode m n K) : Set (Fin n → ℝ) :=
  {x | (∀ i, u.A.mulVec x i ≤ u.b i) ∧ ∀ j, u.lower j ≤ x j ∧ x j ≤ u.upper j}

theorem projection (u : SeparableNonlinearApproximationNode m n K) (root : u.activeBranches = []) :
    u.reconstructedPoint '' u.feasible = u.original := by
  ext x
  constructor
  · rintro ⟨w,hw,rfl⟩
    exact ⟨hw.1.2.1,hw.1.2.2.1⟩
  · intro hx
    have rep (j : Fin n) := (u.approximation j).represent (x j) (by
      rw [(u.approximation_bounds j).1,(u.approximation_bounds j).2]; exact hx.2 j)
    choose w hw hs he using rep
    have e : u.reconstructedPoint w = x := funext he
    exact ⟨w,⟨⟨hw,by rw [e]; exact hx.1,by rw [e]; exact hx.2,
      by simp [branchConstraintsSatisfied,root]⟩,hs⟩,e⟩

/-- The input functions need not be continuous. A numerical quality guarantee
is available whenever a uniform interpolation error has been established. -/
theorem quality (u : SeparableNonlinearApproximationNode m n K)
    (root : u.activeBranches = []) (f : Fin n → ℝ → ℝ) (ε : ℝ)
    (err : ∀ w ∈ u.feasible, |(∑ j, f j (u.reconstructedPoint w j)) - u.approximateObjective w| ≤ ε)
    (hne : u.original.Nonempty) :
    ∃ w ∈ u.feasible, ∀ x ∈ u.original,
      (∑ j, f j (x j)) ≤ (∑ j, f j (u.reconstructedPoint w j)) + 2*ε := by
  rw [← u.projection root] at hne ⊢
  obtain ⟨w,hw,hm,_⟩ := u.optimal_interpolation (Set.image_nonempty.mp hne)
  refine ⟨w,hw,?_⟩
  rintro _ ⟨z,hz,rfl⟩
  linarith [(abs_le.mp (err w hw)).1,(abs_le.mp (err z hz)).2,hm z hz]

end SeparableNonlinearApproximationNode

namespace Exercise916
open scoped Matrix

section Projection
variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
variable {ι : Type} [Fintype ι] {d : ℕ}

/-- Back substitution in Theorem 3.1. Intersect the upper half-lines with
a known upper bound and take the right endpoint. -/
def endpoint (A : Matrix ι (Fin (d+1)) 𝕜) (b : ι → 𝕜) (x : Fin d → 𝕜) (cap : 𝕜) : 𝕜 :=
  let upper := Finset.univ.filter fun i => 0 < A i (Fin.last d)
  let rhs := fun i => (b i - ∑ j : Fin d, A i j.castSucc * x j) / A i (Fin.last d)
  (insert cap (upper.image rhs)).min' (Finset.insert_nonempty _ _)

theorem endpoint_spec (A : Matrix ι (Fin (d+1)) 𝕜) (b : ι → 𝕜) (x : Fin d → 𝕜)
    (cap t : 𝕜) (ht : t ≤ cap) (h : A *ᵥ (Fin.snoc x t) ≤ b) :
    t ≤ endpoint A b x cap ∧ A *ᵥ (Fin.snoc x (endpoint A b x cap)) ≤ b := by
  let upper := Finset.univ.filter fun i => 0 < A i (Fin.last d)
  let rhs := fun i => (b i - ∑ j : Fin d, A i j.castSucc * x j) / A i (Fin.last d)
  have hl : t ≤ endpoint A b x cap := by
    apply Finset.le_min'
    intro a ha
    rcases Finset.mem_insert.mp ha with rfl|ha
    · exact ht
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp ha
    apply (le_div_iff₀ (Finset.mem_filter.mp hi).2).mpr
    have h' := h i
    rw [mulVec_snoc_apply] at h'
    rw [mul_comm]
    exact le_sub_iff_add_le'.mpr h'
  refine ⟨hl,fun i => ?_⟩
  rw [mulVec_snoc_apply]
  by_cases hi : 0 < A i (Fin.last d)
  · have hu : endpoint A b x cap ≤ rhs i := Finset.min'_le _ _
      (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (show i ∈ upper by simp [upper,hi])))
    have h' := (le_div_iff₀ hi).mp hu
    rw [mul_comm] at h'
    exact le_sub_iff_add_le'.mp h'
  · have h' := h i
    rw [mulVec_snoc_apply] at h'
    exact (add_le_add_right (mul_le_mul_of_nonpos_left hl (le_of_not_gt hi)) _).trans h'

/-- Project to the objective coordinate, then recover all eliminated variables.
On infeasible input the caller tests the returned candidate before accepting it. -/
def candidate (d : ℕ) {I : Type} [Fintype I] (A : Matrix I (Fin (d+1)) 𝕜)
    (b : I → 𝕜) (cap : Fin (d+1) → 𝕜) : Fin (d+1) → 𝕜 :=
  match d with
  | 0 => Fin.snoc Fin.elim0 (endpoint A b Fin.elim0 (cap 0))
  | k+1 =>
    let x := candidate k (fourier_step_matrix A) (fourier_step_rhs A b) (fun i => cap i.castSucc)
    Fin.snoc x (endpoint A b x (cap (Fin.last (k+1))))

theorem candidate_spec (A : Matrix ι (Fin (d+1)) 𝕜) (b : ι → 𝕜) (cap : Fin (d+1) → 𝕜)
    (bound : ∀ x, A *ᵥ x ≤ b → x ≤ cap) (z : Fin (d+1) → 𝕜) (hz : A *ᵥ z ≤ b) :
    A *ᵥ candidate d A b cap ≤ b ∧ z 0 ≤ candidate d A b cap 0 := by
  induction d generalizing ι with
  | zero =>
    have he : Fin.snoc (α := fun _ : Fin 1 => 𝕜) Fin.elim0 (z 0) = z := by
      ext i
      fin_cases i
      rfl
    have h := endpoint_spec A b Fin.elim0 (cap 0) (z 0) (bound z hz 0) (by rw [he]; exact hz)
    rw [candidate]
    exact ⟨h.2,h.1⟩
  | succ k ih =>
    let x := candidate k (fourier_step_matrix A) (fourier_step_rhs A b) (fun i => cap i.castSucc)
    have hp : satisfies_fourier_motzkin_step A b (fun i => z i.castSucc) := by
      apply (fourier_motzkin_step_iff_exists_last_coordinate A b _).mpr
      exact ⟨z (Fin.last _),(show A *ᵥ Fin.snoc (Fin.init z) (z (Fin.last _)) ≤ b by rw [Fin.snoc_init_self]; exact hz)⟩
    obtain ⟨hx,ho⟩ := ih (fourier_step_matrix A) (fourier_step_rhs A b)
      (fun i => cap i.castSucc) (by
        intro y hy i
        obtain ⟨t,ht⟩ := (fourier_motzkin_step_iff_exists_last_coordinate A b y).mp hy
        simpa using bound _ ht i.castSucc) _ hp
    obtain ⟨t,ht⟩ := (fourier_motzkin_step_iff_exists_last_coordinate A b x).mp hx
    have h := endpoint_spec A b x (cap (Fin.last _)) t
      (by simpa using bound _ ht (Fin.last _)) ht
    rw [candidate]
    refine ⟨h.2,?_⟩
    change z (Fin.castSucc (0 : Fin (k+1))) ≤ Fin.snoc (α := fun _ : Fin (k+2) => 𝕜) x (endpoint A b x (cap (Fin.last _))) (Fin.castSucc (0 : Fin (k+1)))
    rw [Fin.snoc_castSucc]
    exact ho
end Projection
end Exercise916

namespace Exercise916
open SeparableNonlinearApproximationNode
open scoped Matrix
noncomputable section
variable {m n : ℕ} {K : Fin n → ℕ}
abbrev Form (K : Fin n → ℕ) := Weights K →ₗ[ℝ] ℝ
abbrev Rows (K : Fin n → ℕ) := List (Form K × ℝ)
def holds (rs : Rows K) (w : Weights K) := ∀ row ∈ rs, row.1 w ≤ row.2
def eqRows (f : Form K) (b : ℝ) : Rows K := [(f,b),(-f,-b)]
def each (f : Fin m → Rows K) : Rows K := (List.ofFn f).flatten

@[simp] theorem holds_append (l r : Rows K) (w : Weights K) :
    holds (l ++ r) w ↔ holds l w ∧ holds r w := by simp [holds]; grind
@[simp] theorem holds_single (f : Form K) (b : ℝ) (w : Weights K) :
    holds [(f,b)] w ↔ f w ≤ b := by simp [holds]
@[simp] theorem holds_eq (f : Form K) (b : ℝ) (w : Weights K) :
    holds (eqRows f b) w ↔ f w = b := by simp [holds,eqRows,le_antisymm_iff]
@[simp] theorem holds_each (f : Fin m → Rows K) (w : Weights K) :
    holds (each f) w ↔ ∀ i, holds (f i) w := by
  simp only [each,holds,List.mem_flatten,List.mem_ofFn]
  constructor
  · exact fun h i r hr => h r ⟨_,⟨i,rfl⟩,hr⟩
  · rintro h r ⟨l,⟨i,rfl⟩,hr⟩
    exact h i r hr

def coord (j : Fin n) (k : Fin (K j+2)) : Form K :=
  { toFun := fun w => w j k
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }

def side (p : SOS2BranchChoice K) : Form K :=
  match p.side with
  | .left => ∑ i : Fin (K p.coordinate+2),
      if p.pivot.val.succ < i.val then coord p.coordinate i else 0
  | .right => ∑ i : Fin (K p.coordinate+2),
      if i.val < p.pivot.val.succ then coord p.coordinate i else 0

theorem side_iff (p : SOS2BranchChoice K) (w : Weights K) :
    side p w = 0 ↔ p.holds w := by
  unfold side SOS2BranchChoice.holds
  have h (P : Prop) [Decidable P] (f : Form K) :
      (if P then f else 0) w = (if P then f w else 0) := by split <;> rfl
  cases p.side <;> simp [LinearMap.sum_apply,h,coord,sos2_right_mass,sos2_left_mass]

variable (u : SeparableNonlinearApproximationNode m n K)
def point (j : Fin n) : Form K :=
  ∑ k, (u.approximation j).breakpoints k • coord j k

def obj : Form K := ∑ j, ∑ k, (u.approximation j).values k • coord j k

@[simp] theorem point_apply (j : Fin n) (w : Weights K) :
    point u j w = u.reconstructedPoint w j := by
  simp [point,LinearMap.sum_apply,coord,reconstructedPoint,
    BreakpointApproximation.interpolatedPoint,mul_comm]
@[simp] theorem obj_apply (w : Weights K) : obj u w = u.approximateObjective w := by
  simp [obj,LinearMap.sum_apply,coord,approximateObjective,
    BreakpointApproximation.interpolatedValue,mul_comm]

def rows : Rows K :=
  each (fun j => each (fun k => [(-coord j k,0)]) ++ eqRows (∑ k, coord j k) 1) ++
  each (fun i => [(∑ j, u.A i j • point u j,u.b i)]) ++
  each (fun j => [(-point u j,-u.lower j)] ++ [(point u j,u.upper j)]) ++
  u.activeBranches.flatMap (fun p => eqRows (side p) 0)

theorem rows_spec (w : Weights K) : holds (rows u) w ↔ u.relaxationFeasible w := by
  have h : holds (u.activeBranches.flatMap (fun p => eqRows (side p) 0)) w ↔
      u.branchConstraintsSatisfied w := by
    have e : ∀ L : List (SOS2BranchChoice K),
        holds (L.flatMap (fun p => eqRows (side p) 0)) w ↔ ∀ p ∈ L, p.holds w := by
      intro L
      induction L with
      | nil => simp [holds]
      | cons a l ih => simp [side_iff,ih]
    exact e _
  simp only [rows,holds_append,holds_each,holds_eq,holds_single,h,relaxationFeasible,
    LinearMap.neg_apply,neg_nonpos,neg_le_neg_iff,LinearMap.sum_apply,LinearMap.smul_apply,
    smul_eq_mul,point_apply,Matrix.mulVec,dotProduct,and_assoc]
  rfl
end
end Exercise916

namespace Exercise916
open SeparableNonlinearApproximationNode
open scoped Matrix
noncomputable section
variable {m n : ℕ} {K : Fin n → ℕ}
abbrev Entry (K : Fin n → ℕ) := Σ j : Fin n, Fin (K j + 2)
abbrev dim (K : Fin n → ℕ) := Fintype.card (Entry K)
abbrev Vec (K : Fin n → ℕ) := Fin (dim K + 1) → ℝ
def decode (K : Fin n → ℕ) : Vec K →ₗ[ℝ] Weights K :=
  { toFun := fun x j k => x ((Fintype.equivFin (Entry K) ⟨j,k⟩).succ)
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }

def pack (w : Weights K) (t : ℝ) : Vec K :=
  Fin.cons t (fun i => let p := (Fintype.equivFin (Entry K)).symm i; w p.1 p.2)

@[simp] theorem unpack (w : Weights K) (t : ℝ) : decode K (pack w t) = w := by
  ext j k
  simp [pack,decode]
  exact congrArg (fun p : Entry K => w p.1 p.2) ((Fintype.equivFin (Entry K)).symm_apply_apply ⟨j,k⟩)

variable (u : SeparableNonlinearApproximationNode m n K)
abbrev Index (u : SeparableNonlinearApproximationNode m n K) := Option (Fin (rows u).length)
def lhs : Index u → Vec K →ₗ[ℝ] ℝ
  | none => LinearMap.proj 0 - (obj u).comp (decode K)
  | some i => ((rows u).get i).1.comp (decode K)
def rhs : Index u → ℝ
  | none => 0
  | some i => ((rows u).get i).2

def tableau : Matrix (Index u) (Fin (dim K + 1)) ℝ :=
  fun i j => lhs u i (Pi.single j 1)

theorem tableau_apply (x : Vec K) (i : Index u) : (tableau u *ᵥ x) i = lhs u i x := by
  have h : ∑ j, x j • (Pi.single j 1 : Vec K) = x := by
    ext k
    simp [Finset.sum_apply,Pi.single_apply]
  calc
    _ = lhs u i (∑ j, x j • (Pi.single j 1 : Vec K)) := by
      simp [Matrix.mulVec,dotProduct,tableau,map_sum,mul_comm]
    _ = _ := by rw [h]

theorem tableau_spec (x : Vec K) : tableau u *ᵥ x ≤ rhs u ↔
    u.relaxationFeasible (decode K x) ∧ x 0 ≤ u.approximateObjective (decode K x) := by
  rw [← rows_spec]
  constructor
  · intro h
    constructor
    · intro row hr
      obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hr
      simpa only [tableau_apply,lhs,rhs,LinearMap.comp_apply] using h (some i)
    · simpa [tableau_apply,lhs,rhs,sub_nonpos] using h none
  · rintro ⟨hl,ho⟩ i
    rw [tableau_apply]
    cases i with
    | none => simpa [lhs,rhs,sub_nonpos] using ho
    | some i => exact hl _ (List.get_mem _ _)

def cap : Vec K := Fin.cons (∑ j, ∑ k, |(u.approximation j).values k|) (fun _ => 1)

theorem tableau_bound (x : Vec K) (hx : tableau u *ᵥ x ≤ rhs u) : x ≤ cap u := by
  obtain ⟨hr,ho⟩ := (tableau_spec u x).mp hx
  have low (j) (k) := (hr.1 j).1 k
  have up (j) (k) : decode K x j k ≤ 1 :=
    (Finset.single_le_sum (f := decode K x j) (fun a _ => low j a) (Finset.mem_univ k)).trans_eq
      (hr.1 j).2
  intro i
  cases i using Fin.cases with
  | zero =>
    apply ho.trans
    simp only [cap,Fin.cons_zero,approximateObjective,BreakpointApproximation.interpolatedValue]
    exact Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ =>
      (mul_le_mul_of_nonneg_left (le_abs_self _) (low j k)).trans
        (mul_le_of_le_one_left (abs_nonneg _) (up j k))
  | succ i =>
    obtain ⟨⟨j,k⟩,rfl⟩ := (Fintype.equivFin (Entry K)).surjective i
    simpa [cap,decode] using up j k
end
end Exercise916

namespace Exercise916
open SeparableNonlinearApproximationNode
open scoped Matrix
variable {m n : ℕ} {K : Fin n → ℕ}
variable (u : SeparableNonlinearApproximationNode m n K)

/-- The feasibility test checks a single computed vector against finitely many rows. -/
noncomputable def lp : Option (Weights K) :=
  let x := candidate (dim K) (tableau u) (rhs u) (cap u)
  if ∀ i, (tableau u *ᵥ x) i ≤ rhs u i then some (decode K x) else none

theorem lp_spec :
    match lp u with
    | none => ∀ w, ¬ u.relaxationFeasible w
    | some z => u.relaxationFeasible z ∧
      ∀ w, u.relaxationFeasible w → u.approximateObjective w ≤ u.approximateObjective z := by
  let x := candidate (dim K) (tableau u) (rhs u) (cap u)
  have best (w) (hw : u.relaxationFeasible w) :
      tableau u *ᵥ x ≤ rhs u ∧ u.approximateObjective w ≤ x 0 := by
    have hp : tableau u *ᵥ pack w (u.approximateObjective w) ≤ rhs u := by
      rw [tableau_spec,unpack]
      exact ⟨hw,le_rfl⟩
    exact candidate_spec _ _ _ (tableau_bound u) _ hp
  unfold lp
  dsimp only
  by_cases h : ∀ i, (tableau u *ᵥ x) i ≤ rhs u i
  · rw [if_pos h]
    obtain ⟨hf,ho⟩ := (tableau_spec u x).mp h
    exact ⟨hf,fun w hw => (best w hw).2.trans ho⟩
  · rw [if_neg h]
    exact fun w hw => h (best w hw).1

/-- Finite branch-and-bound control, independent of the scalar representation.
The first child's incumbents set the cutoff for the second child. -/
def branch {D P W R : Type} [LinearOrder R] (opt : D → Option W)
    (children : D → P → D × D) (score : D → W → R) : List P → D → List W → List W
  | ps,u,found =>
    match opt u with
    | none => found
    | some z =>
      if found.any (fun w => decide (score u z ≤ score u w)) then found
      else match ps with
        | [] => z :: found
        | p :: rest =>
          let pair := children u p
          branch opt children score rest pair.2 (branch opt children score rest pair.1 found)

def pair (p : Pivot K) := u.branchChildren p.1 p.2

noncomputable def visit (ps : List (Pivot K)) (found : List (Weights K)) :=
  branch lp pair approximateObjective ps u found

def target (ps : List (Pivot K)) (w : Weights K) : Prop :=
  u.relaxationFeasible w ∧ ∀ p ∈ ps, sos2_branch_separation p.2 (w p.1)

theorem target_cons (p : Pivot K) (ps : List (Pivot K)) (w : Weights K) :
    target u (p :: ps) w ↔ target (pair u p).1 ps w ∨ target (pair u p).2 ps w := by
  simp only [target,List.forall_mem_cons,pair,branchChildren,relaxationFeasible,
    branchConstraintsSatisfied_leftChild,branchConstraintsSatisfied_rightChild,
    SOS2BranchChoice.holds_left,SOS2BranchChoice.holds_right,sos2_branch_separation]
  simp only [leftChild,rightChild,reconstructedPoint]
  tauto
end Exercise916

namespace Exercise916
open SeparableNonlinearApproximationNode
variable {m n : ℕ} {K : Fin n → ℕ}
variable (u : SeparableNonlinearApproximationNode m n K)

theorem visit_spec (ps : List (Pivot K)) (found : List (Weights K)) :
    let out := visit u ps found
    (∀ w ∈ found, w ∈ out) ∧ (∀ w ∈ out, w ∈ found ∨ target u ps w) ∧
    ∀ w, target u ps w → ∃ z ∈ out, u.approximateObjective w ≤ u.approximateObjective z := by
  induction ps generalizing u found
  all_goals
    have h := lp_spec u
    rw [visit,branch]
    cases he : lp u
    · rw [he] at h
      exact ⟨fun _ hw => hw,fun _ hw => Or.inl hw,fun w hw => (h w hw.1).elim⟩
    rename_i z
    rw [he] at h
    dsimp only at h ⊢
    split
    · rename_i hc
      obtain ⟨v,hv,hc'⟩ := List.any_eq_true.mp hc
      refine ⟨fun _ hw => hw,fun _ hw => Or.inl hw,fun w hw => ⟨v,hv,?_⟩⟩
      exact (h.2 w hw.1).trans (of_decide_eq_true hc')
  case nil.some.isFalse =>
    refine ⟨fun _ hw => List.mem_cons_of_mem _ hw,?_,fun w hw =>
      ⟨z,List.mem_cons_self,h.2 w hw.1⟩⟩
    intro w hw
    rcases List.mem_cons.mp hw with rfl|hw
    · exact Or.inr ⟨h.1,by simp⟩
    · exact Or.inl hw
  case cons.some.isFalse p ps ih _ =>
    have h₁ := ih (pair u p).1 found
    have h₂ := ih (pair u p).2 (visit (pair u p).1 ps found)
    refine ⟨fun w hw => h₂.1 w (h₁.1 w hw),?_,?_⟩
    · intro w hw
      rw [target_cons]
      rcases h₂.2.1 w hw with hl|hr
      · exact (h₁.2.1 w hl).imp_right Or.inl
      · exact Or.inr (Or.inr hr)
    · intro w hw
      rcases (target_cons u p ps w).mp hw with hl|hr
      · obtain ⟨z,hz,hb⟩ := h₁.2.2 w hl
        exact ⟨z,h₂.1 z hz,hb⟩
      · exact h₂.2.2 w hr

theorem target_full (w : Weights K) :
    target u Finset.univ.toList w ↔ w ∈ u.feasible := by
  constructor
  · rintro ⟨hr,hs⟩
    exact ⟨hr,fun i => (all_pivots (hr.1 i)).mp (fun p => hs ⟨i,p⟩ (by simp))⟩
  · rintro ⟨hr,hs⟩
    exact ⟨hr,fun p _ => (all_pivots (hr.1 p.1)).mpr (hs p.1) p.2⟩

noncomputable def solve : Option (Weights K) :=
  (visit u Finset.univ.toList []).argmax u.approximateObjective

theorem solve_spec :
    (solve u = none ↔ u.feasible = ∅) ∧
    ∀ z ∈ solve u, z ∈ u.feasible ∧
      ∀ w ∈ u.feasible, u.approximateObjective w ≤ u.approximateObjective z := by
  have h := visit_spec u Finset.univ.toList []
  let out := visit u Finset.univ.toList []
  have feas (w) (hw : w ∈ out) : w ∈ u.feasible :=
    (target_full u w).mp ((h.2.1 w hw).resolve_left (by simp))
  constructor
  · rw [solve,List.argmax_eq_none,Set.eq_empty_iff_forall_notMem]
    constructor
    · intro he w hw
      obtain ⟨v,hv,_⟩ := h.2.2 w ((target_full u w).mpr hw)
      simp [he] at hv
    · intro hn
      exact List.eq_nil_iff_forall_not_mem.mpr (fun w hw => hn w (feas w hw))
  · intro z hz
    refine ⟨feas z (List.argmax_mem hz),fun w hw => ?_⟩
    obtain ⟨v,hv,hl⟩ := h.2.2 w ((target_full u w).mpr hw)
    exact hl.trans (List.le_of_mem_argmax hv hz)
end Exercise916

namespace Exercise916
open SeparableNonlinearApproximationNode
variable {m n : ℕ} {K : Fin n → ℕ} (u : SeparableNonlinearApproximationNode m n K)

theorem solve_original (root : u.activeBranches = []) :
    (solve u = none ↔ u.original = ∅) ∧
      ∀ w ∈ solve u, u.reconstructedPoint w ∈ u.original := by
  rw [← u.projection root]
  exact ⟨by simpa using (solve_spec u).1,
    fun w hw => ⟨w,((solve_spec u).2 w hw).1,rfl⟩⟩

theorem solve_quality (root : u.activeBranches = []) (f : Fin n → ℝ → ℝ) (ε : ℝ)
    (err : ∀ w ∈ u.feasible, |(∑ j, f j (u.reconstructedPoint w j)) - u.approximateObjective w| ≤ ε)
    {w : Weights K} (hw : w ∈ solve u) (x : Fin n → ℝ) (hx : x ∈ u.original) :
    (∑ j, f j (x j)) ≤ (∑ j, f j (u.reconstructedPoint w j)) + 2*ε := by
  rw [← u.projection root] at hx
  obtain ⟨z,hz,rfl⟩ := hx
  obtain ⟨h,hm⟩ := (solve_spec u).2 w hw
  linarith [(abs_le.mp (err w h)).1,(abs_le.mp (err z hz)).2,hm z hz]
end Exercise916

namespace Exercise916.Rational
open scoped Matrix
section Projection
variable {I : Type} [Fintype I] {d : ℕ}

def realMat {J : Type} (A : Matrix I J ℚ) : Matrix I J ℝ := fun i j => A i j
def realVec {J : Type} (x : J → ℚ) : J → ℝ := fun j => x j

omit [Fintype I] in
theorem cast_feasible (A : Matrix I (Fin d) ℚ) (b : I → ℚ) (x : Fin d → ℚ) :
    realMat A *ᵥ realVec x ≤ realVec b ↔ A *ᵥ x ≤ b := by
  simp [Pi.le_def,Matrix.mulVec,dotProduct,realMat,realVec,← Rat.cast_mul,← Rat.cast_sum]

/-- Project the rational rows, but allow arbitrary real feasible points. -/
theorem project (A : Matrix I (Fin (d+1)) ℚ) (b : I → ℚ) (x : Fin d → ℝ) :
    realMat (fourier_step_matrix A) *ᵥ x ≤ realVec (fourier_step_rhs A b) ↔
    ∃ t : ℝ, realMat A *ᵥ Fin.snoc x t ≤ realVec b := by
  rw [← fourier_motzkin_step_iff_exists_last_coordinate, satisfies_fourier_motzkin_step_iff]
  constructor
  · intro h
    constructor
    · intro i k hi hk
      have hp : 0 < A i (Fin.last d) := by simpa [realMat] using hi
      have hn : A k (Fin.last d) < 0 := by simpa [realMat] using hk
      have hp' := h (Sum.inl (⟨i,hp⟩,⟨k,hn⟩))
      simpa [Matrix.mulVec,dotProduct,realMat,realVec,fourier_step_matrix,fourier_step_rhs,
        Finset.mul_sum,Finset.sum_sub_distrib,sub_mul,mul_assoc] using hp'
    · intro i hi
      have hz : A i (Fin.last d) = 0 := by simpa [realMat] using hi
      simpa [Matrix.mulVec,dotProduct,realMat,realVec,fourier_step_matrix,fourier_step_rhs]
        using h (Sum.inr ⟨i,hz⟩)
  · rintro ⟨h,hz⟩ (⟨⟨i,hi⟩,⟨k,hk⟩⟩|⟨i,hi⟩)
    · simpa [Matrix.mulVec,dotProduct,realMat,realVec,fourier_step_matrix,fourier_step_rhs,
        Finset.mul_sum,Finset.sum_sub_distrib,sub_mul,mul_assoc] using
        h i k (by simpa [realMat] using hi) (by simpa [realMat] using hk)
    · simpa [Matrix.mulVec,dotProduct,realMat,realVec,fourier_step_matrix,fourier_step_rhs]
        using hz i (by simpa [realMat] using hi)

/-- The right endpoint computed over ℚ dominates even irrational extensions. -/
theorem lift_endpoint (A : Matrix I (Fin (d+1)) ℚ) (b : I → ℚ) (x : Fin d → ℚ)
    (cap : ℚ) (t : ℝ) (ht : t ≤ cap) (h : realMat A *ᵥ Fin.snoc (realVec x) t ≤ realVec b) :
    t ≤ ((endpoint A b x cap : ℚ) : ℝ) ∧ A *ᵥ Fin.snoc x (endpoint A b x cap) ≤ b := by
  have hl : t ≤ ((endpoint A b x cap : ℚ) : ℝ) := by
    unfold endpoint
    dsimp only
    generalize_proofs hp
    have hm := Finset.min'_mem _ hp
    generalize Finset.min' _ hp = y at hm ⊢
    rcases Finset.mem_insert.mp hm with rfl | hy
    · exact ht
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hy
    have h' := h i
    rw [mulVec_snoc_apply] at h'
    simp only [realMat,realVec] at h'
    push_cast
    rw [le_div_iff₀ (by exact_mod_cast (Finset.mem_filter.mp hi).2 :
      (0 : ℝ) < A i (Fin.last d)),mul_comm]
    exact le_sub_iff_add_le'.mpr h'
  refine ⟨hl,?_⟩
  apply (cast_feasible _ _ _).mp
  have he : realVec (Fin.snoc (α := fun _ : Fin (d+1) => ℚ) x (endpoint A b x cap)) =
      Fin.snoc (realVec x) ((endpoint A b x cap : ℚ) : ℝ) := by
    funext i
    cases i using Fin.lastCases <;> simp [realVec]
  rw [he]
  intro i
  rw [mulVec_snoc_apply]
  by_cases hi : 0 < A i (Fin.last d)
  · let upper := Finset.univ.filter fun i => 0 < A i (Fin.last d)
    let rhs := fun i => (b i - ∑ j : Fin d, A i j.castSucc * x j) / A i (Fin.last d)
    have hu : endpoint A b x cap ≤ rhs i := Finset.min'_le _ _
      (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (show i ∈ upper by simp [upper,hi])))
    have hu' := (le_div_iff₀ hi).mp hu
    rw [mul_comm] at hu'
    simp only [realMat,realVec]
    exact_mod_cast le_sub_iff_add_le'.mp hu'
  · have h' := h i
    rw [mulVec_snoc_apply] at h'
    exact (add_le_add_right (mul_le_mul_of_nonpos_left hl
      (show realMat A i (Fin.last d) ≤ 0 by simpa [realMat] using le_of_not_gt hi)) _).trans h'

theorem lift_candidate (A : Matrix I (Fin (d+1)) ℚ) (b : I → ℚ) (cap : Fin (d+1) → ℚ)
    (bound : ∀ x, realMat A *ᵥ x ≤ realVec b → x ≤ realVec cap)
    (z : Fin (d+1) → ℝ) (hz : realMat A *ᵥ z ≤ realVec b) :
    A *ᵥ candidate d A b cap ≤ b ∧ z 0 ≤ (candidate d A b cap 0 : ℚ) := by
  induction d generalizing I with
  | zero =>
    have he : Fin.snoc (α := fun _ : Fin 1 => ℝ) (realVec Fin.elim0) (z 0) = z := by
      ext i
      fin_cases i
      rfl
    have h := lift_endpoint A b Fin.elim0 (cap 0) (z 0) (bound z hz 0) (by rw [he]; exact hz)
    rw [candidate]
    exact ⟨h.2,h.1⟩
  | succ k ih =>
    let x := candidate k (fourier_step_matrix A) (fourier_step_rhs A b) (fun i => cap i.castSucc)
    have hp := (project A b (Fin.init z)).mpr ⟨z (Fin.last _),by rw [Fin.snoc_init_self]; exact hz⟩
    obtain ⟨hx,ho⟩ := ih (fourier_step_matrix A) (fourier_step_rhs A b)
      (fun i => cap i.castSucc) (by
        intro y hy i
        obtain ⟨t,ht⟩ := (project A b y).mp hy
        simpa [realVec] using bound _ ht i.castSucc) _ hp
    obtain ⟨t,ht⟩ := (project A b (realVec x)).mp ((cast_feasible _ _ x).mpr hx)
    have h := lift_endpoint A b x (cap (Fin.last _)) t
      (by simpa [realVec] using bound _ ht (Fin.last _)) ht
    rw [candidate]
    refine ⟨h.2,?_⟩
    change z (Fin.castSucc (0 : Fin (k+1))) ≤
      ((Fin.snoc (α := fun _ : Fin (k+2) => ℚ) x (endpoint A b x (cap (Fin.last _)))
        (Fin.castSucc (0 : Fin (k+1)))) : ℚ)
    rw [Fin.snoc_castSucc]
    exact ho
end Projection

open SeparableNonlinearApproximationNode
variable {n m : ℕ} {K : Fin n → ℕ}
abbrev QWeights (K : Fin n → ℕ) := (j : Fin n) → Fin (K j+2) → ℚ
def numbering (K : Fin n → ℕ) : Entry K ≃ Fin (dim K) :=
  toLex.trans (Fintype.orderIsoFinOfCardEq (Lex (Entry K)) rfl).symm.toEquiv

structure Data (m : ℕ) (K : Fin n → ℕ) where
  A : Matrix (Fin m) (Fin n) ℚ
  b : Fin m → ℚ
  knots : QWeights K
  values : QWeights K
  increasing : ∀ j, StrictMono (knots j)

variable (u : Data m K)
noncomputable def model (s : List (SOS2BranchChoice K)) :
    SeparableNonlinearApproximationNode m n K where
  A := realMat u.A
  b := realVec u.b
  lower j := u.knots j 0
  upper j := u.knots j (Fin.last _)
  approximation j := ⟨realVec (u.knots j), realVec (u.values j), by
    intro i k hi
    simpa [realVec] using u.increasing j hi⟩
  activeBranches := s
  approximation_bounds _ := ⟨rfl,rfl⟩
end Exercise916.Rational

namespace Exercise916.Rational
open SeparableNonlinearApproximationNode
open scoped Matrix
variable {n m d : ℕ} {K : Fin n → ℕ}

abbrev Row (d : ℕ) := Fin d → ℚ
abbrev System (d : ℕ) := List (Row d × ℚ)
noncomputable def value (x : Fin d → ℝ) (r : Row d) : ℝ := realVec r ⬝ᵥ x
@[simp] theorem value_single (x : Fin d → ℝ) (i : Fin d) :
    value x (Pi.single i 1) = x i := by
  unfold value dotProduct
  rw [Finset.sum_eq_single i]
  · simp [realVec]
  · intro j _ hj
    simp [realVec,hj]
  · simp
@[simp] theorem value_zero (x : Fin d → ℝ) : value x 0 = 0 := by simp [value,dotProduct,realVec]
@[simp] theorem value_neg (x : Fin d → ℝ) (r : Row d) :
    value x (-r) = -value x r := by simp [value,dotProduct,realVec,Finset.sum_neg_distrib]
@[simp] theorem value_sub (x : Fin d → ℝ) (a b : Row d) :
    value x (a-b) = value x a - value x b := by
  simp [value,dotProduct,realVec,sub_mul,Finset.sum_sub_distrib]
@[simp] theorem value_scale (x : Fin d → ℝ) (r : Row d) (c : ℚ) :
    value x (c • r) = (c : ℝ) * value x r := by
  simp [value,dotProduct,realVec,Finset.mul_sum,mul_assoc]
@[simp] theorem value_sum {I : Type} (x : Fin d → ℝ) (s : Finset I) (r : I → Row d) :
    value x (∑ i ∈ s, r i) = ∑ i ∈ s, value x (r i) := by
  simp [value,dotProduct,realVec,Finset.sum_apply,Finset.sum_mul]
  exact Finset.sum_comm
@[simp] theorem value_if (x : Fin d → ℝ) (p : Prop) [Decidable p] (r : Row d) :
    value x (if p then r else 0) = if p then value x r else 0 := by split <;> simp

def valid (rs : System d) (x : Fin d → ℝ) := ∀ row ∈ rs, value x row.1 ≤ row.2
def equality (f : Row d) (b : ℚ) : System d := [(f,b),(-f,-b)]
def block (f : Fin m → System d) : System d := (List.ofFn f).flatten

@[simp] theorem valid_append (l r : System d) (x : Fin d → ℝ) :
    valid (l ++ r) x ↔ valid l x ∧ valid r x := by simp [valid]; grind
@[simp] theorem valid_single (f : Row d) (b : ℚ) (x : Fin d → ℝ) :
    valid [(f,b)] x ↔ value x f ≤ b := by simp [valid]
@[simp] theorem valid_eq (f : Row d) (b : ℚ) (x : Fin d → ℝ) :
    valid (equality f b) x ↔ value x f = b := by rw [le_antisymm_iff]; simp [valid,equality]
@[simp] theorem valid_block (f : Fin m → System d) (x : Fin d → ℝ) :
    valid (block f) x ↔ ∀ i, valid (f i) x := by
  simp only [block,valid,List.mem_flatten,List.mem_ofFn]
  constructor
  · exact fun h i r hr => h r ⟨_,⟨i,rfl⟩,hr⟩
  · rintro h r ⟨l,⟨i,rfl⟩,hr⟩
    exact h i r hr

def readWeights (K : Fin n → ℕ) {R : Type} (x : Fin (dim K+1) → R)
    (j : Fin n) (k : Fin (K j+2)) : R := x ((numbering K ⟨j,k⟩).succ)

def weight (K : Fin n → ℕ) (j : Fin n) (k : Fin (K j+2)) : Row (dim K+1) :=
  Pi.single (numbering K ⟨j,k⟩).succ 1
def sideRow (p : SOS2BranchChoice K) : Row (dim K+1) :=
  match p.side with
  | .left => ∑ i : Fin (K p.coordinate+2),
      if p.pivot.val.succ < i.val then weight K p.coordinate i else 0
  | .right => ∑ i : Fin (K p.coordinate+2),
      if i.val < p.pivot.val.succ then weight K p.coordinate i else 0

theorem sideRow_spec (p : SOS2BranchChoice K) (x : Vec K) :
    value x (sideRow p) = 0 ↔ p.holds (readWeights K x) := by
  unfold sideRow SOS2BranchChoice.holds
  cases p.side <;> simp [sos2_right_mass,sos2_left_mass,weight,readWeights]

variable (u : Data m K) (s : List (SOS2BranchChoice K))
def location (j : Fin n) : Row (dim K+1) :=
  ∑ k, u.knots j k • weight K j k
def objective : Row (dim K+1) :=
  ∑ j, ∑ k, u.values j k • weight K j k

theorem location_spec (j : Fin n) (x : Vec K) :
    value x (location u j) = (model u s).reconstructedPoint (readWeights K x) j := by
  simp [location,weight,model,readWeights,reconstructedPoint,
    BreakpointApproximation.interpolatedPoint,realVec,mul_comm]

theorem objective_spec (x : Vec K) :
    value x (objective u) = (model u s).approximateObjective (readWeights K x) := by
  simp [objective,weight,model,readWeights,approximateObjective,
    BreakpointApproximation.interpolatedValue,realVec,mul_comm]

def constraints : System (dim K+1) :=
  block (fun j => block (fun k => [(-weight K j k,0)]) ++ equality (∑ k, weight K j k) 1) ++
  block (fun i => [(∑ j, u.A i j • location u j,u.b i)]) ++
  block (fun j => [(-location u j,-u.knots j 0)] ++ [(location u j,u.knots j (Fin.last _))]) ++
  s.flatMap (fun p => equality (sideRow p) 0) ++
  [(Pi.single 0 1 - objective u,0)]

theorem constraints_spec (x : Vec K) : valid (constraints u s) x ↔
    (model u s).relaxationFeasible (readWeights K x) ∧
    x 0 ≤ (model u s).approximateObjective (readWeights K x) := by
  have h : valid (s.flatMap (fun p => equality (sideRow p) 0)) x ↔
      (model u s).branchConstraintsSatisfied (readWeights K x) := by
    change _ ↔ ∀ p ∈ s, p.holds (readWeights K x)
    induction s with
    | nil => simp [valid]
    | cons a l ih => simp [sideRow_spec,ih]
  simp only [constraints,valid_append,valid_block,valid_eq,valid_single,h,
    value_neg,value_sum,value_scale,value_single,value_sub,Rat.cast_zero,Rat.cast_one,Rat.cast_neg,
    sub_nonpos,neg_nonpos,neg_le_neg_iff,location_spec u s,objective_spec u s,weight,
    relaxationFeasible,Matrix.mulVec,dotProduct,and_assoc]
  rfl
end Exercise916.Rational

namespace Exercise916.Rational
open SeparableNonlinearApproximationNode
open scoped Matrix
variable {m n d : ℕ} {K : Fin n → ℕ}

def matrix (rs : System d) : Matrix (Fin rs.length) (Fin d) ℚ := fun i => (rs.get i).1
def limits (rs : System d) (i : Fin rs.length) := (rs.get i).2

theorem matrix_spec (rs : System d) (x : Fin d → ℝ) :
    realMat (matrix rs) *ᵥ x ≤ realVec (limits rs) ↔ valid rs x := by
  constructor
  · intro h row hr
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hr
    exact h i
  · exact fun h i => h _ (List.get_mem _ i)

def embed (w : QWeights K) : Weights K := fun j => realVec (w j)
noncomputable def encode (w : Weights K) (t : ℝ) : Vec K :=
  Fin.cons t (fun i => let p := (numbering K).symm i; w p.1 p.2)

@[simp] theorem read_encode (w : Weights K) (t : ℝ) : readWeights K (encode w t) = w := by
  ext j k
  simp only [readWeights,encode,Fin.cons_succ]
  exact congrArg (fun p : Entry K => w p.1 p.2) ((numbering K).symm_apply_apply ⟨j,k⟩)

variable (u : Data m K) (s : List (SOS2BranchChoice K))
def upper : Row (dim K+1) := Fin.cons (∑ j, ∑ k, |u.values j k|) (fun _ => 1)

theorem upper_spec (x : Vec K) (hx : valid (constraints u s) x) : x ≤ realVec (upper u) := by
  obtain ⟨hr,ho⟩ := (constraints_spec u s x).mp hx
  have low (j) (k) := (hr.1 j).1 k
  have up (j) (k) : readWeights K x j k ≤ 1 :=
    (Finset.single_le_sum (f := readWeights K x j) (fun a _ => low j a) (Finset.mem_univ k)).trans_eq
      (hr.1 j).2
  intro i
  cases i using Fin.cases with
  | zero =>
    apply ho.trans
    simp only [upper,realVec,Fin.cons_zero,Rat.cast_sum,Rat.cast_abs,
      approximateObjective,BreakpointApproximation.interpolatedValue,model]
    exact Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ =>
      (mul_le_mul_of_nonneg_left (le_abs_self _) (low j k)).trans
        (mul_le_of_le_one_left (abs_nonneg _) (up j k))
  | succ i =>
    obtain ⟨⟨j,k⟩,rfl⟩ := (numbering K).surjective i
    simpa [upper,readWeights,realVec] using up j k

def selected (P : Fin m → Prop) [DecidablePred P] : List {i // P i} :=
  (List.finRange m).filterMap fun i => if h : P i then some ⟨i,h⟩ else none

theorem selected_mem (P : Fin m → Prop) [DecidablePred P] (i : {j // P j}) : i ∈ selected P := by
  apply List.mem_filterMap.mpr
  exact ⟨i.val,List.mem_finRange _,by simp [i.property]⟩

def indices (A : Matrix (Fin m) (Fin (d+1)) ℚ) : List (FourierStepIndex A) :=
  ((selected fun i => 0 < A i (Fin.last d)).flatMap fun i =>
    (selected fun j => A j (Fin.last d) < 0).map fun j => Sum.inl (i,j)) ++
    (selected fun i => A i (Fin.last d) = 0).map Sum.inr

theorem indices_mem (A : Matrix (Fin m) (Fin (d+1)) ℚ) (i : FourierStepIndex A) :
    i ∈ indices A := by
  rcases i with ⟨i,j⟩|i
  · exact List.mem_append_left _ (List.mem_flatMap.mpr
      ⟨i,selected_mem _ i,List.mem_map.mpr ⟨j,selected_mem _ j,rfl⟩⟩)
  · exact List.mem_append_right _ (List.mem_map.mpr ⟨i,selected_mem _ i,rfl⟩)

def stage (rs : System (d+1)) : System d :=
  let A := matrix rs
  (indices A).map fun i => ((fourier_step_matrix A i),fourier_step_rhs A (limits rs) i)

theorem stage_spec (rs : System (d+1)) (x : Fin d → ℝ) :
    valid (stage rs) x ↔ ∃ t : ℝ, valid rs (Fin.snoc x t) := by
  simp only [← matrix_spec rs,← project]
  constructor
  · intro h i
    have hi := h _ (List.mem_map_of_mem (f := fun i =>
      ((fourier_step_matrix (matrix rs) i),fourier_step_rhs (matrix rs) (limits rs) i))
        (indices_mem (matrix rs) i))
    exact hi
  · intro h row hr
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hr
    exact h i

/-- Store values, not delayed applications of the coefficient functions. -/
def fromArray (v : Vector ℚ d) : Row d := fun i => v[i.val]

theorem fromArray_ofFn (f : Row d) : fromArray (Vector.ofFn f) = f := by
  ext i
  simp [fromArray]

@[noinline] def materialize (rs : System d) : List (Vector ℚ d × ℚ) :=
  rs.map fun z => (Vector.ofFn z.1,z.2)

def cached (rs : System d) : System d :=
  (materialize rs).map fun z => (fromArray z.1,z.2)
theorem cached_eq (rs : System d) : cached rs = rs := by
  simp [materialize,cached,List.map_map,Function.comp_def,fromArray_ofFn]

/-- Same Fourier rows and back substitution as candidate. Each level returns
an array so that checking the final candidate does not repeat elimination. -/
def recoverArray (d : ℕ) (rs : System (d+1)) (cap : Row (d+1)) : Vector ℚ (d+1) :=
  match d with
  | 0 => Vector.ofFn (Fin.snoc Fin.elim0 (endpoint (matrix rs) (limits rs) Fin.elim0 (cap 0)))
  | k+1 =>
    let v := recoverArray k (cached (stage rs)) (fun i => cap i.castSucc)
    let x := fromArray v
    Vector.ofFn (Fin.snoc x (endpoint (matrix rs) (limits rs) x (cap (Fin.last _))))

def recover (d : ℕ) (rs : System (d+1)) (cap : Row (d+1)) : Row (d+1) :=
  fromArray (recoverArray d rs cap)

theorem recover_succ (k : ℕ) (rs : System (k+2)) (cap : Row (k+2)) :
    recover (k+1) rs cap =
    let x := recover k (stage rs) (fun i => cap i.castSucc)
    Fin.snoc x (endpoint (matrix rs) (limits rs) x (cap (Fin.last _))) := by
  unfold recover
  rw [recoverArray,cached_eq,fromArray_ofFn]

theorem recover_spec (rs : System (d+1)) (cap : Row (d+1))
    (bound : ∀ x, valid rs x → x ≤ realVec cap)
    (z : Fin (d+1) → ℝ) (hz : valid rs z) :
    matrix rs *ᵥ recover d rs cap ≤ limits rs ∧ z 0 ≤ (recover d rs cap 0 : ℚ) := by
  induction d with
  | zero =>
    rw [recover,recoverArray,fromArray_ofFn]
    exact lift_candidate (matrix rs) (limits rs) cap
      (fun x h => bound x ((matrix_spec rs x).mp h)) z ((matrix_spec rs z).mpr hz)
  | succ k ih =>
    let x := recover k (stage rs) (fun i => cap i.castSucc)
    have hp := (stage_spec rs (Fin.init z)).mpr ⟨z (Fin.last _),by rw [Fin.snoc_init_self]; exact hz⟩
    obtain ⟨hx,ho⟩ := ih (stage rs) (fun i => cap i.castSucc) (by
      intro y hy i
      obtain ⟨t,ht⟩ := (stage_spec rs y).mp hy
      simpa [realVec] using bound _ ht i.castSucc) _ hp
    obtain ⟨t,ht⟩ := (stage_spec rs (realVec x)).mp
      ((matrix_spec _ _).mp ((cast_feasible _ _ x).mpr hx))
    have h := lift_endpoint (matrix rs) (limits rs) x (cap (Fin.last _)) t
      (by simpa [realVec] using bound _ ht (Fin.last _)) ((matrix_spec _ _).mpr ht)
    rw [recover_succ]
    refine ⟨h.2,?_⟩
    change z (Fin.castSucc (0 : Fin (k+1))) ≤
      ((Fin.snoc (α := fun _ : Fin (k+2) => ℚ) x
        (endpoint (matrix rs) (limits rs) x (cap (Fin.last _)))
        (Fin.castSucc (0 : Fin (k+1)))) : ℚ)
    rw [Fin.snoc_castSucc]
    exact ho

def optimum : Option (QWeights K) :=
  let rs := cached (constraints u s)
  let A := matrix rs
  let b := limits rs
  let v := recoverArray (dim K) rs (upper u)
  let x := fromArray v
  if ∀ i, (A *ᵥ x) i ≤ b i then some (readWeights K x) else none

theorem optimum_spec :
    match optimum u s with
    | none => ∀ w, ¬ (model u s).relaxationFeasible w
    | some z => (model u s).relaxationFeasible (embed z) ∧
      ∀ w, (model u s).relaxationFeasible w →
        (model u s).approximateObjective w ≤ (model u s).approximateObjective (embed z) := by
  let rs := constraints u s
  let A := matrix rs
  let b := limits rs
  let x := fromArray (recoverArray (dim K) rs (upper u))
  have best (w) (hw : (model u s).relaxationFeasible w) :
      A *ᵥ x ≤ b ∧ (model u s).approximateObjective w ≤ (x 0 : ℝ) := by
    have hp : realMat A *ᵥ encode w ((model u s).approximateObjective w) ≤ realVec b := by
      rw [matrix_spec,constraints_spec,read_encode]
      exact ⟨hw,le_rfl⟩
    exact recover_spec rs (upper u) (upper_spec u s) _ ((matrix_spec rs _).mp hp)
  unfold optimum
  rw [cached_eq]
  dsimp only
  by_cases h : ∀ i, (A *ᵥ x) i ≤ b i
  · rw [if_pos h]
    have hc := (matrix_spec rs _).mp ((cast_feasible A b x).mpr h)
    obtain ⟨hf,ho⟩ := (constraints_spec u s _).mp hc
    exact ⟨hf,fun w hw => (best w hw).2.trans ho⟩
  · rw [if_neg h]
    exact fun w hw => h (best w hw).1
end Exercise916.Rational

namespace Exercise916.Rational
open SeparableNonlinearApproximationNode
variable {m n : ℕ} {K : Fin n → ℕ}

def pivots (K : Fin n → ℕ) : List (Pivot K) :=
  (List.ofFn fun j : Fin n => List.ofFn fun p : Fin (K j) => (⟨j,p⟩ : Pivot K)).flatten

theorem mem_pivots (p : Pivot K) : p ∈ pivots K := by
  rcases p with ⟨j,p⟩
  simp only [pivots,List.mem_flatten,List.mem_ofFn]
  exact ⟨_,⟨j,rfl⟩,List.mem_ofFn.mpr ⟨p,rfl⟩⟩

def children (s : List (SOS2BranchChoice K)) (p : Pivot K) :=
  (SOS2BranchChoice.left p.1 p.2 :: s, SOS2BranchChoice.right p.1 p.2 :: s)

variable (u : Data m K)
def score (w : QWeights K) := ∑ j, ∑ k, w j k * u.values j k
def pointQ (w : QWeights K) (j : Fin n) := ∑ k, w j k * u.knots j k

theorem score_cast (s : List (SOS2BranchChoice K)) (w : QWeights K) :
    (score u w : ℝ) = (model u s).approximateObjective (embed w) := by
  simp [score,model,embed,realVec,approximateObjective,BreakpointApproximation.interpolatedValue]

theorem point_cast (s : List (SOS2BranchChoice K)) (w : QWeights K) :
    realVec (pointQ u w) = (model u s).reconstructedPoint (embed w) := by
  ext j
  simp [pointQ,model,embed,realVec,reconstructedPoint,BreakpointApproximation.interpolatedPoint]

def visit (s : List (SOS2BranchChoice K)) (ps : List (Pivot K)) (found : List (QWeights K)) :=
  branch (optimum u) children (fun _ => score u) ps s found

theorem visit_spec (s : List (SOS2BranchChoice K)) (ps : List (Pivot K)) (found : List (QWeights K)) :
    let out := visit u s ps found
    (∀ w ∈ found, w ∈ out) ∧ (∀ w ∈ out, w ∈ found ∨ target (model u s) ps (embed w)) ∧
    ∀ w, target (model u s) ps w →
      ∃ z ∈ out, (model u s).approximateObjective w ≤ (score u z : ℝ) := by
  induction ps generalizing s found
  all_goals
    have h := optimum_spec u s
    rw [visit,branch]
    cases he : optimum u s
    · rw [he] at h
      exact ⟨fun _ hw => hw,fun _ hw => Or.inl hw,fun w hw => (h w hw.1).elim⟩
    rename_i z
    rw [he] at h
    dsimp only at h ⊢
    split
    · rename_i hc
      obtain ⟨v,hv,hc'⟩ := List.any_eq_true.mp hc
      refine ⟨fun _ hw => hw,fun _ hw => Or.inl hw,fun w hw => ⟨v,hv,?_⟩⟩
      refine (h.2 w hw.1).trans ?_
      rw [← score_cast]
      exact Rat.cast_le.mpr (of_decide_eq_true hc')
  case nil.some.isFalse =>
    refine ⟨fun _ hw => List.mem_cons_of_mem _ hw,?_,fun w hw =>
      ⟨z,List.mem_cons_self,by rw [score_cast u s]; exact h.2 w hw.1⟩⟩
    intro w hw
    rcases List.mem_cons.mp hw with rfl|hw
    · exact Or.inr ⟨h.1,by simp⟩
    · exact Or.inl hw
  case cons.some.isFalse p ps ih _ =>
    have h₁ := ih (children s p).1 found
    have h₂ := ih (children s p).2 (visit u (children s p).1 ps found)
    refine ⟨fun w hw => h₂.1 w (h₁.1 w hw),?_,?_⟩
    · intro w hw
      rw [target_cons]
      rcases h₂.2.1 w hw with hl|hr
      · exact (h₁.2.1 w hl).imp_right Or.inl
      · exact Or.inr (Or.inr hr)
    · intro w hw
      rcases (target_cons (model u s) p ps w).mp hw with hl|hr
      · obtain ⟨z,hz,hb⟩ := h₁.2.2 w hl
        exact ⟨z,h₂.1 z hz,hb⟩
      · exact h₂.2.2 w hr

theorem target_spec (w : Weights K) :
    target (model u []) (pivots K) w ↔ w ∈ (model u []).feasible := by
  constructor
  · rintro ⟨hr,hs⟩
    exact ⟨hr,fun i => (all_pivots (hr.1 i)).mp (fun p => hs ⟨i,p⟩ (mem_pivots _))⟩
  · rintro ⟨hr,hs⟩
    exact ⟨hr,fun p _ => (all_pivots (hr.1 p.1)).mpr (hs p.1) p.2⟩

def solve : Option (QWeights K) :=
  (visit u [] (pivots K) []).argmax (score u)

/-- The competitors quantified over here have arbitrary real weights. -/
theorem solve_spec :
    (solve u = none ↔ (model u []).feasible = ∅) ∧
    ∀ z ∈ solve u, embed z ∈ (model u []).feasible ∧
      ∀ w ∈ (model u []).feasible, (model u []).approximateObjective w ≤ (score u z : ℝ) := by
  have h := visit_spec u [] (pivots K) []
  let out := visit u [] (pivots K) []
  have feas (w) (hw : w ∈ out) : embed w ∈ (model u []).feasible :=
    (target_spec u _).mp ((h.2.1 w hw).resolve_left (by simp))
  constructor
  · rw [solve,List.argmax_eq_none,Set.eq_empty_iff_forall_notMem]
    constructor
    · intro he w hw
      obtain ⟨v,hv,_⟩ := h.2.2 w ((target_spec u w).mpr hw)
      simp [he] at hv
    · intro hn
      exact List.eq_nil_iff_forall_not_mem.mpr (fun w hw => hn _ (feas w hw))
  · intro z hz
    refine ⟨feas z (List.argmax_mem hz),fun w hw => ?_⟩
    obtain ⟨v,hv,hl⟩ := h.2.2 w ((target_spec u w).mpr hw)
    exact hl.trans (Rat.cast_le.mpr (List.le_of_mem_argmax hv hz))

/-- The complete rational entry point returns a point and its interpolated value. -/
def answer : Option ((Fin n → ℚ) × ℚ) :=
  (solve u).map fun w => (pointQ u w,score u w)

theorem answer_spec :
    (answer u = none ↔ (model u []).original = ∅) ∧
    ∀ p ∈ answer u, realVec p.1 ∈ (model u []).original ∧
      (∃ w ∈ (model u []).feasible, (model u []).reconstructedPoint w = realVec p.1 ∧
        (model u []).approximateObjective w = (p.2 : ℝ)) ∧
      ∀ w ∈ (model u []).feasible, (model u []).approximateObjective w ≤ (p.2 : ℝ) := by
  have he := (model u []).projection (by rfl)
  constructor
  · simp [answer,← he,(solve_spec u).1]
  · intro p hp
    have hp' : ∃ w ∈ solve u, (pointQ u w,score u w) = p := by
      unfold answer at hp
      cases h : solve u <;> simp [h] at hp ⊢
      exact hp
    obtain ⟨w,hw,rfl⟩ := hp'
    obtain ⟨hf,hm⟩ := (solve_spec u).2 w hw
    exact ⟨by rw [← he]; exact ⟨embed w,hf,(point_cast u [] w).symm⟩,⟨embed w,hf,
      (point_cast u [] w).symm,(score_cast u [] w).symm⟩,hm⟩
end Exercise916.Rational

namespace Exercise916.Rational
variable {n m : ℕ} {K : Fin n → ℕ}

/-- Validate raw samples before solving. An invalid table is distinct from
an infeasible LP. -/
def run (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ) (knots values : QWeights K) :
    Except String (Option ((Fin n → ℚ) × ℚ)) :=
  if h : ∀ j, ∀ a b : Fin (K j+2), a < b → knots j a < knots j b then
    .ok (answer ⟨A,b,knots,values,fun j _ _ hab => h j _ _ hab⟩)
  else .error "Breakpoints must be strictly increasing"

theorem run_model (u : Data m K) :
    run u.A u.b u.knots u.values = .ok (answer u) := by
  unfold run
  rw [dif_pos (show ∀ j, ∀ a b : Fin (K j+2), a < b → u.knots j a < u.knots j b
    from fun j _ _ h => u.increasing j h)]

theorem run_error (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ) (k v : QWeights K) :
    (run A b k v).toOption = none ↔ ¬ ∀ j, StrictMono (k j) := by
  unfold run
  split
  · rename_i h
    exact iff_of_false (Option.some_ne_none _) (not_not.mpr (fun j _ _ hab => h j _ _ hab))
  · rename_i h
    exact iff_of_true rfl (fun hh => h (fun j _ _ hab => hh j hab))
end Exercise916.Rational
