/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import Mathlib
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.List.Count
import Mathlib.Data.List.OfFn
import Mathlib.Algebra.Ring.Parity
import Mathlib.Tactic

-- Declarations for this item will be appended below by the statement pipeline.

-- Domain-style sampling for this file:
-- * primary domain: branch-and-bound node enumeration for a symmetric binary MILP
-- * sampled owner abstractions:
--   - `List Bool` together with `List.count` / `List.count_true_add_count_false` for the
--     source-facing partial-assignment path and its canonical count statistics
--   - `EnumerationTree` from nearby Chapter 9 files for exercises whose public object is an
--     explicit recursive tree
--   - `Finset.product` / `Finset.erase` for the symmetry-reduced node set indexed by count pairs
-- * primitive data: a partial assignment path and the closure property for the unpruned node set
-- * derived API: the pair of fixed-`1` and fixed-`0` counts, and the finite pruned node set built
--   from those canonical count pairs
-- This file's public object is the source-facing reachable-node set, not a recursive tree, so the
-- owner abstraction stays at `List Bool`; the redundant one-off symmetry-class alias is deleted in
-- favor of the canonical count-pair expression itself.

section Exercise920

/-- A branch-and-bound node for the binary variables of Exercise 9.20 is represented by the list
of `0/1` values fixed along the root-to-node path. -/
abbrev Exercise920PartialAssignment := List Bool

/-- At a node of the Exercise 9.20 instance, the LP relaxation still attains the lower bound `0`
exactly when the fixed `1`-values and fixed `0`-values are both at most `n / 2` and at least one
binary variable remains free. -/
def exercise_9_20_lp_relaxation_still_open
    (n : ℕ) (σ : Exercise920PartialAssignment) : Prop :=
  σ.count true ≤ n / 2 ∧
    σ.count false ≤ n / 2 ∧
    σ.length < n

/-- `IsExercise920VariableBranchingTreeWithoutIsomorphismPruning n nodes` means that `nodes`
contains the root node and branches on every node whose LP relaxation for Exercise 9.20 still has
lower bound `0`. This is the unpruned variable-branching model used in part (i). -/
def IsExercise920VariableBranchingTreeWithoutIsomorphismPruning
    (n : ℕ) (nodes : Finset Exercise920PartialAssignment) : Prop :=
  ([] : Exercise920PartialAssignment) ∈ nodes ∧
    ∀ ⦃σ : Exercise920PartialAssignment⦄,
      σ ∈ nodes →
        exercise_9_20_lp_relaxation_still_open n σ →
          σ ++ [false] ∈ nodes ∧ σ ++ [true] ∈ nodes

/-- Every binary partial assignment of length at most `n / 2` survives in the unpruned
branch-and-bound tree for Exercise 9.20, because for odd `n` the LP relaxation at each such node
still has lower bound `0`. -/
theorem exercise_9_20_shallow_partial_assignments_survive
    (n : ℕ)
    (hn : Odd n)
    {nodes : Finset Exercise920PartialAssignment}
    (htree : IsExercise920VariableBranchingTreeWithoutIsomorphismPruning n nodes)
    {σ : Exercise920PartialAssignment}
    (hσ : σ.length ≤ n / 2) :
    σ ∈ nodes := by
  obtain ⟨m, rfl⟩ := hn
  have hmdiv : (2 * m + 1) / 2 = m := by
    omega
  have hsurvive :
      ∀ {τ : Exercise920PartialAssignment}, τ.length ≤ m → τ ∈ nodes := by
    intro τ hτ
    -- Reverse induction matches the tree rule that appends one branching decision at a time.
    induction τ using List.reverseRecOn with
    | nil =>
        simpa using htree.1
    | append_singleton τ b ih =>
        have hτlen : τ.length ≤ m := by
          have hτsucc : τ.length + 1 ≤ m := by
            simpa using hτ
          omega
        have hτmem : τ ∈ nodes := ih hτlen
        -- Every predecessor at depth at most `m` still has LP lower bound `0`.
        have hopen : exercise_9_20_lp_relaxation_still_open (2 * m + 1) τ := by
          refine ⟨?_, ?_, ?_⟩
          · simpa [hmdiv] using (List.count_le_length (a := true) (l := τ)).trans hτlen
          · simpa [hmdiv] using (List.count_le_length (a := false) (l := τ)).trans hτlen
          · omega
        have hchildren := htree.2 hτmem hopen
        -- The last bit of the assignment selects the corresponding child.
        cases b with
        | false =>
            simpa using hchildren.1
        | true =>
            simpa using hchildren.2
  have hσm : σ.length ≤ m := by
    simpa [hmdiv] using hσ
  exact hsurvive hσm

/-- Helper for Exercise 9.20: Boolean lists of length `k` are in bijection with functions
`Fin k → Bool`, so there are exactly `2 ^ k` of them. -/
lemma exercise_9_20_binary_lists_of_length_card
    (k : ℕ) :
    (Finset.univ.image (fun f : Fin k → Bool => List.ofFn f)).card = 2 ^ k := by
  classical
  -- Count fixed-length Boolean assignments through the canonical `List.ofFn` encoding.
  rw [Finset.card_image_of_injective
    (s := (Finset.univ : Finset (Fin k → Bool)))
    List.ofFn_injective]
  simp

/-- Exercise 9.20 (1). For the binary program `min z` subject to `2 * ∑ i, x_i + z = n`,
`x_i ∈ {0,1}`, and `z ≥ 0` with `n` odd, any branch-and-bound algorithm that uses variable
branching, uses the LP relaxation for lower bounds, and does not use isomorphism pruning has an
enumeration tree with at least `2 ^ (n / 2)` nodes. -/
theorem exercise_9_20_enumeration_tree_size_lower_bound_without_isomorphism_pruning
    (n : ℕ)
    (hn : Odd n)
    {nodes : Finset Exercise920PartialAssignment}
    (htree : IsExercise920VariableBranchingTreeWithoutIsomorphismPruning n nodes) :
    2 ^ (n / 2) ≤ nodes.card := by
  obtain ⟨m, rfl⟩ := hn
  have hmdiv : (2 * m + 1) / 2 = m := by
    omega
  let assignments : Finset Exercise920PartialAssignment :=
    Finset.univ.image (fun f : Fin m → Bool => List.ofFn f)
  have hsubset : assignments ⊆ nodes := by
    intro σ hσ
    rcases Finset.mem_image.mp hσ with ⟨f, -, rfl⟩
    have hlen : (List.ofFn f).length ≤ (2 * m + 1) / 2 := by
      simp [hmdiv]
    -- Every full depth-`m` Boolean assignment survives inside the unpruned tree.
    exact exercise_9_20_shallow_partial_assignments_survive
      (n := 2 * m + 1)
      (hn := odd_two_mul_add_one m)
      (htree := htree)
      (σ := List.ofFn f)
      hlen
  have hassignments_card : assignments.card = 2 ^ m := by
    simpa [assignments] using exercise_9_20_binary_lists_of_length_card m
  have hlower : 2 ^ m ≤ nodes.card := by
    -- The explicit family of length-`m` Boolean assignments injects into the node set.
    calc
      2 ^ m = assignments.card := hassignments_card.symm
      _ ≤ nodes.card := Finset.card_le_card hsubset
  simpa [hmdiv] using hlower

/-- The symmetry-reduced node set for Exercise 9.20 records one representative for each canonical
count pair `(a, b)` of fixed `1`-values and fixed `0`-values that can occur in the
isomorphism-pruned enumeration tree, including the boundary nodes obtained when one count first
reaches `n / 2 + 1`; equivalently it is the square `0 ≤ a, b ≤ n / 2 + 1` with the impossible
corner `(n / 2 + 1, n / 2 + 1)` removed. -/
def exercise_9_20_isomorphism_pruned_nodes (n : ℕ) : Finset (ℕ × ℕ) :=
  let k := n / 2
  ((Finset.range (k + 2)).product (Finset.range (k + 2))).erase (k + 1, k + 1)

/-- The explicit symmetry-reduced count-pair node set from Exercise 9.20 has cardinality
`(n / 2 + 1) * (n / 2 + 3)`. This is the reusable core count of the canonical count-pair model,
independent of the oddness hypothesis used in the source-facing branch-and-bound statement. -/
theorem exercise_9_20_isomorphism_pruned_nodes_card
    (n : ℕ) :
    (exercise_9_20_isomorphism_pruned_nodes n).card = (n / 2 + 1) * (n / 2 + 3) := by
  classical
  unfold exercise_9_20_isomorphism_pruned_nodes
  set k := n / 2
  have hcorner :
      (k + 1, k + 1) ∈ (Finset.range (k + 2)).product (Finset.range (k + 2)) := by
    simp [Finset.mem_product]
  have hsquare :
      ((Finset.range (k + 2)).product (Finset.range (k + 2))).card = (k + 2) * (k + 2) := by
    calc
      ((Finset.range (k + 2)).product (Finset.range (k + 2))).card
          = (Finset.range (k + 2)).card * (Finset.range (k + 2)).card :=
            Finset.card_product (Finset.range (k + 2)) (Finset.range (k + 2))
      _ = (k + 2) * (k + 2) := by
            simp
  -- Count the full square of count pairs and remove the unique impossible corner.
  rw [Finset.card_erase_of_mem hcorner, hsquare]
  have hmain : (k + 2) * (k + 2) = (k + 1) * (k + 3) + 1 := by
    nlinarith
  have hpos : 1 ≤ (k + 2) * (k + 2) := by
    nlinarith
  rw [Nat.sub_eq_iff_eq_add hpos]
  exact hmain

/-- Exercise 9.20 (2). When isomorphism pruning is used, the branch-and-bound tree is reduced to
one node for each possible count pair `(a, b)` of fixed `1`-values and fixed `0`-values, so its
size is `(n / 2 + 1) * (n / 2 + 3)`. -/
theorem exercise_9_20_enumeration_tree_size_with_isomorphism_pruning
    (n : ℕ) :
    (exercise_9_20_isomorphism_pruned_nodes n).card = (n / 2 + 1) * (n / 2 + 3) := by
  simpa using exercise_9_20_isomorphism_pruned_nodes_card n

end Exercise920

namespace Exercise920

/-- Even the next level after floor(n/2) is present. -/
theorem real_exponent_bound (n : ℕ) (ho : Odd n)
    {nodes : Finset Exercise920PartialAssignment}
    (ht : IsExercise920VariableBranchingTreeWithoutIsomorphismPruning n nodes) :
    (2:ℝ) ^ ((n:ℝ)/2) ≤ (nodes.card : ℝ) := by
  obtain ⟨k,rfl⟩ := ho
  have hk : (2*k+1)/2 = k := by omega
  have hsub : (Finset.univ.image (fun f : Fin (k+1) → Bool => List.ofFn f)) ⊆ nodes := by
    rintro σ hσ
    obtain ⟨f,_,rfl⟩ := Finset.mem_image.mp hσ
    generalize he : List.ofFn f = l
    have hl : l.length = k+1 := by simp [← he]
    induction l using List.reverseRecOn with
    | nil => simp at hl
    | append_singleton l b _ =>
      have hlen : l.length = k := by simpa using hl
      have hmem := exercise_9_20_shallow_partial_assignments_survive _ (odd_two_mul_add_one k)
        ht (σ := l) (by omega)
      have hop : exercise_9_20_lp_relaxation_still_open (2*k+1) l :=
        ⟨(List.count_le_length).trans (by omega),(List.count_le_length).trans (by omega),by omega⟩
      cases b
      · exact (ht.2 hmem hop).1
      · exact (ht.2 hmem hop).2
  have hh := Finset.card_le_card hsub
  rw [exercise_9_20_binary_lists_of_length_card] at hh
  calc
    _ ≤ (2:ℝ) ^ ((k+1:ℕ):ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by push_cast; linarith)
    _ = (2:ℝ) ^ (k+1) := Real.rpow_natCast _ _
    _ ≤ _ := by exact_mod_cast hh

/-- LP at a node with a ones, b zeros, r free coordinates. -/
def zeroRelaxation (a r n : ℕ) : Prop :=
  ∃ x : Fin r → ℝ, (∀ i, 0 ≤ x i ∧ x i ≤ 1) ∧ 2 * ((a:ℝ) + ∑ i, x i) = n

theorem lp_criterion {a b r k : ℕ} (hs : a+b+r = 2*k+1) :
    zeroRelaxation a r (2*k+1) ↔ a ≤ k ∧ b ≤ k := by
  have he : (a:ℝ)+b+r = 2*k+1 := by exact_mod_cast hs
  constructor
  · rintro ⟨x,hx,hh⟩
    have lo := Finset.sum_nonneg (s := Finset.univ) (fun i _ => (hx i).1)
    have hi := Finset.sum_le_sum (s := Finset.univ) (fun i _ => (hx i).2)
    simp at hi
    push_cast at hh
    have ha : (a:ℝ) < k+1 := by linarith
    have hb : (b:ℝ) < k+1 := by linarith
    exact ⟨Nat.le_of_lt_succ (by exact_mod_cast ha), Nat.le_of_lt_succ (by exact_mod_cast hb)⟩
  · rintro ⟨ha,hb⟩
    have hr : (0:ℝ) < r := by exact_mod_cast (show 0 < r by omega)
    have h₁ : (a:ℝ) ≤ k := by exact_mod_cast ha
    have h₂ : (b:ℝ) ≤ k := by exact_mod_cast hb
    refine ⟨fun _ => ((k:ℝ)+1/2-a)/r,fun i => ⟨div_nonneg (by linarith) hr.le,
      (div_le_iff₀ hr).mpr (by linarith)⟩,?_⟩
    simp [mul_div_cancel₀ _ hr.ne']
    <;> linarith

/-- Branch from each surviving count pair and merge identical pairs. -/
inductive Visit (k : ℕ) : ℕ → ℕ → Prop
  | root : Visit k 0 0
  | one {a b} : Visit k a b → a ≤ k → b ≤ k → Visit k (a+1) b
  | zero {a b} : Visit k a b → a ≤ k → b ≤ k → Visit k a (b+1)

theorem visit_iff (k a b : ℕ) :
    Visit k a b ↔ (a,b) ∈ exercise_9_20_isomorphism_pruned_nodes (2*k+1) := by
  have e : (2*k+1)/2 = k := by omega
  simp [exercise_9_20_isomorphism_pruned_nodes,e,Finset.mem_erase,ne_eq,
    Prod.mk.injEq,Finset.mem_product,Finset.mem_range]
  constructor
  · intro h
    induction h <;> omega
  · intro h
    have inside (i j : ℕ) (hi : i ≤ k) (hj : j ≤ k) : Visit k i j := by
      induction j with
      | zero =>
        induction i with
        | zero => exact .root
        | succ i ih => exact .one (ih (by omega)) (by omega) hj
      | succ j ih => exact .zero (ih (by omega)) hi (by omega)
    by_cases ha : a ≤ k
    · by_cases hb : b ≤ k
      · exact inside a b ha hb
      · rw [show b=k+1 by omega]; exact .zero (inside a k ha le_rfl) ha le_rfl
    · have hb : b ≤ k := by omega
      rw [show a=k+1 by omega]; exact .one (inside k b le_rfl hb) le_rfl hb

theorem visit_count (k : ℕ) :
    ∃ nodes : Finset (ℕ × ℕ), (∀ a b, (a,b) ∈ nodes ↔ Visit k a b) ∧
      nodes.card = (k+1)*(k+3) := by
  refine ⟨exercise_9_20_isomorphism_pruned_nodes (2*k+1),fun a b => (visit_iff k a b).symm,?_⟩
  rw [exercise_9_20_isomorphism_pruned_nodes_card,show (2*k+1)/2 = k by omega]

end Exercise920

namespace Exercise920

/-- Paths before identification. A step appends one decision to an open LP node. -/
inductive Path (k : ℕ) : List Bool → Prop
  | root : Path k []
  | child {p} : Path k p → exercise_9_20_lp_relaxation_still_open (2*k+1) p →
      ∀ b, Path k (p ++ [b])

theorem counts (p : List Bool) : p.count true + p.count false = p.length := by
  induction p with
  | nil => rfl
  | cons b p ih => cases b <;> simp <;> omega

theorem perm_iff (p q : List Bool) :
    p.Perm q ↔ p.count true = q.count true ∧ p.count false = q.count false := by
  rw [List.perm_iff_count]
  exact ⟨fun h => ⟨h true,h false⟩,fun h b => by cases b; exact h.2; exact h.1⟩

theorem path_open (k : ℕ) (p : List Bool) :
    exercise_9_20_lp_relaxation_still_open (2*k+1) p ↔
      p.count true ≤ k ∧ p.count false ≤ k := by
  unfold exercise_9_20_lp_relaxation_still_open
  have := counts p
  omega

theorem path_iff_visit (k a b : ℕ) :
    Visit k a b ↔ ∃ p, Path k p ∧ p.count true = a ∧ p.count false = b := by
  constructor
  · intro h
    induction h with
    | root => exact ⟨[],.root,rfl,rfl⟩
    | one _ ha hb ih =>
      obtain ⟨p,hp,rfl,rfl⟩ := ih
      exact ⟨_,.child hp ((path_open _ _).mpr ⟨ha,hb⟩) true,by simp,by simp⟩
    | zero _ ha hb ih =>
      obtain ⟨p,hp,rfl,rfl⟩ := ih
      exact ⟨_,.child hp ((path_open _ _).mpr ⟨ha,hb⟩) false,by simp,by simp⟩
  · rintro ⟨p,hp,rfl,rfl⟩
    induction hp with
    | root => exact .root
    | child _ h d ih =>
      obtain ⟨ha,hb⟩ := (path_open _ _).mp h
      cases d
      · simpa using Visit.zero ih ha hb
      · simpa using Visit.one ih ha hb

theorem integer_gap {k a : ℕ} {z : ℝ} (hz : 0 ≤ z) (he : 2*(a:ℝ)+z=2*k+1) :
    1 ≤ z := by
  have h : (a:ℝ) < k+1 := by linarith
  have ha : a < k+1 := by exact_mod_cast h
  have hl : (a:ℝ) ≤ k := by exact_mod_cast Nat.le_of_lt_succ ha
  linarith

theorem pruned_count (k : ℕ) :
    ∃ s : Finset (ℕ × ℕ), s.card = (k+1)*(k+3) ∧ ∀ a b,
      (a,b) ∈ s ↔ ∃ p, Path k p ∧ p.count true = a ∧ p.count false = b := by
  obtain ⟨s,hs,hc⟩ := visit_count k
  exact ⟨s,hc,fun a b => (hs a b).trans (path_iff_visit k a b)⟩

end Exercise920
