/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import Mathlib
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_5.ch9_sec9_5_exercise_9_13

open scoped BigOperators

-- Domain-style sampling for this file:
-- * primary domain: branch-and-bound enumeration trees for a symmetric binary MILP
-- * sampled owner abstractions:
--   - Chapter 9.5 `EnumerationTree` with its canonical `rootLabel` and `size` API
--   - Exercise 9.20's explicit source-facing enumeration object, which keeps only the symmetry
--     reduced data instead of rebuilding tree owners
--   - Exercise 9.21's recall-only pattern for purely canonical upstream notions
-- * source/core/bridge triage:
--   - `Exercise922Node` and the recursive tree are source-facing
--   - `EnumerationTree` is the core/canonical owner
--   - the public root/size theorems are bridge facts derived from that owner API
-- * primitive data: the explicit node labels and the recursive left-spine/right-leaf tree shape
-- * derived API: canonical `EnumerationTree.rootLabel` and `EnumerationTree.size` facts

section Exercise922

/-- The `0,1` feasible set from Exercise 9.22: binary vectors whose coordinates satisfy the
triple inequalities `x_i + x_j + x_k ≤ 2` on distinct indices. -/
def exercise_9_22_feasible_set (n : ℕ) : Set (Fin n → ℝ) :=
  {x |
    (∀ i : Fin n, x i = 0 ∨ x i = 1) ∧
      ∀ ⦃i j k : Fin n⦄, i < j → j < k → x i + x j + x k ≤ 2}

/-- The objective function `∑_{j=1}^n x_j` from Exercise 9.22. -/
def exercise_9_22_objective {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  ∑ j : Fin n, x j

/-- A node in the explicit Exercise 9.22 branch-and-bound tree. `spine m` means that the first `m`
variables have been fixed to `0` by repeated left branches. `rightLeaf m` is the right child
obtained by branching on `x_m = 1`, after which orbital fixing sets every other still-unfixed
variable to `0`. -/
inductive Exercise922Node where
  /-- The left-spine node after fixing the first `m` variables to `0`. -/
  | spine (m : ℕ)
  /-- The right child obtained by fixing `x_m = 1` and all other unfixed variables to `0`. -/
  | rightLeaf (m : ℕ)

/-- The subtree obtained after `m` successive left branches, with `remaining` variables still
unfixed before the next branch or terminal LP solve. When at most two variables remain unfixed,
the LP relaxation is already integral and the node is a leaf. -/
def exercise_9_22_complete_enumeration_tree_aux (m : ℕ) : ℕ → EnumerationTree Exercise922Node
  | 0 => .leaf (.spine m)
  | 1 => .leaf (.spine m)
  | 2 => .leaf (.spine m)
  | k + 3 =>
      .branch (.spine m)
        (exercise_9_22_complete_enumeration_tree_aux (m + 1) (k + 2))
        (.leaf (.rightLeaf m))

/-- Historical candidate shape. Its first right-child fixing is invalid;
see Exercise922.invalid_fixing and the certified replacement below. -/
def exercise_9_22_complete_enumeration_tree (n : ℕ) : EnumerationTree Exercise922Node :=
  exercise_9_22_complete_enumeration_tree_aux 0 n

/-- Once at most two variables remain unfixed, the Exercise 9.22 recursion stops and the current
left-spine node is fathomed as a leaf. -/
theorem exercise_9_22_complete_enumeration_tree_aux_eq_leaf
    (m remaining : ℕ)
    (hremaining : remaining ≤ 2) :
    exercise_9_22_complete_enumeration_tree_aux m remaining = .leaf (.spine m) := by
  cases remaining with
  | zero => rfl
  | succ remaining =>
      cases remaining with
      | zero => rfl
      | succ remaining =>
          cases remaining with
          | zero => rfl
          | succ remaining =>
              omega

/-- When at least three variables remain unfixed, the Exercise 9.22 recursion branches at the
current left-spine node, continues recursively on the left child, and fathoms the right child
after orbital fixing. -/
theorem exercise_9_22_complete_enumeration_tree_aux_eq_branch
    (m k : ℕ) :
    exercise_9_22_complete_enumeration_tree_aux m (k + 3) =
      .branch (.spine m)
        (exercise_9_22_complete_enumeration_tree_aux (m + 1) (k + 2))
        (.leaf (.rightLeaf m)) :=
  rfl

/-- Every recursive Exercise 9.22 subtree is rooted at the current left-spine node. -/
theorem exercise_9_22_complete_enumeration_tree_aux_root
    (m remaining : ℕ) :
    (exercise_9_22_complete_enumeration_tree_aux m remaining).rootLabel = .spine m := by
  cases remaining with
  | zero => rfl
  | succ remaining =>
      cases remaining with
      | zero => rfl
      | succ remaining =>
          cases remaining with
          | zero => rfl
          | succ k => rfl

/-- Once at least three variables remain unfixed, the recursive Exercise 9.22 subtree has the
expected left-spine size `2 * remaining - 3`. -/
theorem exercise_9_22_complete_enumeration_tree_aux_size
    (m k : ℕ) :
    (exercise_9_22_complete_enumeration_tree_aux m (k + 3)).size = 2 * k + 3 := by
  induction k generalizing m with
  | zero => rfl
  | succ k ih =>
      change (exercise_9_22_complete_enumeration_tree_aux (m + 1) (k + 3)).size + 1 + 1 =
        2 * (k + 1) + 3
      rw [ih (m + 1)]
      omega

/-- The root of the Exercise 9.22 tree is the node where no variable has yet been fixed to `0`. -/
theorem exercise_9_22_complete_enumeration_tree_root
    (n : ℕ) :
    (exercise_9_22_complete_enumeration_tree n).rootLabel = .spine 0 := by
  simpa [exercise_9_22_complete_enumeration_tree] using
    exercise_9_22_complete_enumeration_tree_aux_root 0 n

/-- The Exercise 9.22 complete enumeration tree has `2 * n - 3` nodes for `n ≥ 3`. -/
theorem exercise_9_22_complete_enumeration_tree_size
    (n : ℕ)
    (hn : 3 ≤ n) :
    (exercise_9_22_complete_enumeration_tree n).size = 2 * n - 3 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  simpa [exercise_9_22_complete_enumeration_tree, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc,
    Nat.mul_add] using exercise_9_22_complete_enumeration_tree_aux_size 0 k

end Exercise922

namespace Exercise922

variable {n : ℕ} {i j : Fin n} {x : Fin n → ℝ}

/-- Process the one child first. At each zero child the remaining free
indices form a single orbit. Count fixing at the same node. -/
def tree (i j : Fin n) : EnumerationTree (List (Fin n × Bool)) :=
  .branch [] (.branch [(i,true)] (.leaf [(i,true),(j,true)]) (.leaf [(i,true),(j,false)]))
    (.leaf [(i,false)])

def unit (i : Fin n) (k : Fin n) : ℝ := if k = i then 1 else 0

theorem triple (hx : x ∈ exercise_9_22_feasible_set n)
    {a b c : Fin n} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    x a + x b + x c ≤ 2 := by
  rcases lt_or_gt_of_ne hab with h|h <;>
    rcases lt_or_gt_of_ne hac with k|k <;> rcases lt_or_gt_of_ne hbc with l|l <;>
    first | linarith [hx.2 h l] | linarith [hx.2 h k] | linarith [hx.2 k h] |
      linarith [hx.2 k l] | linarith [hx.2 l k] | linarith [hx.2 l h]

theorem permute (hx : x ∈ exercise_9_22_feasible_set n) (σ : Equiv.Perm (Fin n)) :
    x ∘ σ ∈ exercise_9_22_feasible_set n := by
  exact ⟨fun i => hx.1 _,fun _ _ _ h g =>
    triple hx (σ.injective.ne h.ne) (σ.injective.ne (h.trans g).ne) (σ.injective.ne g.ne)⟩

theorem pair_valid (hij : i ≠ j) : unit i + unit j ∈ exercise_9_22_feasible_set n := by
  constructor
  · intro k
    simp only [Pi.add_apply,unit]
    split_ifs <;> norm_num <;> grind
  · intro a b c h g
    have hsum (k : Fin n) : unit k a + unit k b + unit k c ≤ 1 := by
      unfold unit
      split_ifs <;> norm_num <;> omega
    simp only [Pi.add_apply]
    linarith [hsum i,hsum j]

theorem two_fixed (hx : x ∈ exercise_9_22_feasible_set n) (hij : i ≠ j)
    (hi : x i = 1) (hj : x j = 1) : x = unit i + unit j := by
  funext k
  by_cases h : k = i
  · simp [h,unit,hi,hij]
  by_cases g : k = j
  · simp [g,unit,hj,hij.symm]
  have ht := triple hx hij (Ne.symm h) (Ne.symm g)
  simp [unit,h,g]
  rcases hx.1 k with he|he <;> linarith

/-- The permutations are explicit. The second swap fixes the first one,
as required by the stabilizer in the orbital fixing rule. -/
theorem leaves_cover (hij : i ≠ j) (hx : x ∈ exercise_9_22_feasible_set n) :
    ∃ σ : Equiv.Perm (Fin n), x ∘ σ = 0 ∨ x ∘ σ = unit i ∨ x ∘ σ = unit i + unit j := by
  by_cases h : ∃ k, x k = 1
  · obtain ⟨k,hk⟩ := h
    let τ := Equiv.swap i k
    let y := x ∘ τ
    have hy := permute hx τ
    have hi : y i = 1 := by simp [y,τ,hk]
    by_cases g : ∃ l, l ≠ i ∧ y l = 1
    · obtain ⟨l,hl,hl'⟩ := g
      let π := Equiv.swap j l
      have hp : π i = i := Equiv.swap_apply_of_ne_of_ne hij hl.symm
      refine ⟨π.trans τ,Or.inr (Or.inr ?_)⟩
      exact two_fixed (permute hy π) hij (by change y (π i) = 1; rwa [hp])
        (by change y (π j) = 1; simp [π,hl'])
    · refine ⟨τ,Or.inr (Or.inl ?_)⟩
      funext l
      by_cases hl : l = i
      · simpa [hl,unit] using hi
      · simpa [unit,hl] using (hy.1 l).resolve_right (fun he => g ⟨l,hl,he⟩)
  · refine ⟨Equiv.refl _,Or.inl ?_⟩
    exact funext fun k => (hx.1 k).resolve_right (fun he => h ⟨k,he⟩)

theorem complete_tree (hij : i ≠ j) :
    (tree i j).size = 5 ∧
    IsGreatest (exercise_9_22_objective '' exercise_9_22_feasible_set n) 2 := by
  refine ⟨rfl,⟨_,pair_valid hij,by norm_num [exercise_9_22_objective,unit,Finset.sum_add_distrib]⟩,?_⟩
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨σ,h⟩ := leaves_cover hij hx
  have he : exercise_9_22_objective x = exercise_9_22_objective (x ∘ σ) := (Equiv.sum_comp σ x).symm
  rw [he]
  rcases h with h|h|h <;> rw [h] <;>
    norm_num [exercise_9_22_objective,unit,Finset.sum_add_distrib]

theorem invalid_fixing :
    let x := unit (0 : Fin 4) + unit 1
    let z := unit (0 : Fin 4)
    x ∈ exercise_9_22_feasible_set 4 ∧ z ∈ exercise_9_22_feasible_set 4 ∧
    x 0 = 1 ∧ z 0 = 1 ∧ exercise_9_22_objective x = 2 ∧ exercise_9_22_objective z = 1 := by
  refine ⟨pair_valid (by decide),⟨?_,?_⟩,?_⟩
  · intro i; unfold unit; split <;> simp
  · intro a b c hab hbc
    unfold unit
    split_ifs <;> norm_num <;> omega
  · norm_num [exercise_9_22_objective,unit,Finset.sum_add_distrib]

end Exercise922

namespace Exercise922
variable {n : ℕ}

/-- At each terminal label keep just the entries fixed to one. -/
def terminal : EnumerationTree (List (Fin n × Bool)) → Set (Fin n → ℝ)
  | .leaf l => {fun k => if (k,true) ∈ l then 1 else 0}
  | .branch _ a b => terminal a ∪ terminal b

theorem terminal_eq {i j : Fin n} (hij : i ≠ j) :
    terminal (tree i j) = ({unit i + unit j} ∪ {unit i}) ∪ {0} := by
  have he : (fun k => if (k,true) ∈ [(i,true),(j,true)] then (1:ℝ) else 0) = unit i + unit j := by
    funext k
    simp [unit]
    split_ifs <;> grind
  simp only [tree,terminal,he]
  simp [Pi.zero_def]
  rfl

theorem certified_tree {i j : Fin n} (hij : i ≠ j) :
    terminal (tree i j) ⊆ exercise_9_22_feasible_set n ∧
    ∀ x ∈ exercise_9_22_feasible_set n, ∃ σ : Equiv.Perm (Fin n),
      x ∘ σ ∈ terminal (tree i j) ∧ exercise_9_22_objective (x ∘ σ) = exercise_9_22_objective x := by
  rw [terminal_eq hij]
  constructor
  · rintro x ((h|h)|h)
    · rw [Set.mem_singleton_iff] at h
      exact h.symm ▸ pair_valid hij
    · rw [Set.mem_singleton_iff] at h
      subst x
      constructor
      · intro k; unfold unit; split <;> simp
      · intro a b c hab hbc
        unfold unit
        split_ifs <;> norm_num <;> omega
    · rw [Set.mem_singleton_iff] at h
      simp [h,exercise_9_22_feasible_set]
  · intro x hx
    obtain ⟨σ,h⟩ := leaves_cover hij hx
    refine ⟨σ,?_,Equiv.sum_comp σ x⟩
    simp only [Set.mem_union,Set.mem_singleton_iff]
    tauto

end Exercise922
