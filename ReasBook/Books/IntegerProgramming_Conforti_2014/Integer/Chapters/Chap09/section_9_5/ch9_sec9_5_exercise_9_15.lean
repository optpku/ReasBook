/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.Dedup
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap08.section_8_2.ch8_sec8_2_example_8_12

open scoped BigOperators

-- Semantic recall note: no deferred Lean semantic-search tool such as `lean_leansearch` was
-- available via `tool_search` in this environment, so this file is formalized directly from the
-- local finite-family 1-tree/Lagrangian pattern used elsewhere in Chapters 8 and 9.

section Exercise915

variable {E : Type} [DecidableEq E]

/-- A branch-and-bound node for the symmetric traveling salesman problem records the edges already
forced into every descendant tour and the edges forbidden in every descendant tour. -/
structure SymmetricTspBranchNode (E : Type) where
  required : Finset E
  forbidden : Finset E

namespace SymmetricTspBranchNode

/-- A branch-and-bound node is consistent when no edge is simultaneously required and forbidden. -/
def Consistent (node : SymmetricTspBranchNode E) : Prop :=
  Disjoint node.required node.forbidden

/-- An edge set respects a branch-and-bound node when it contains every required edge and avoids
every forbidden edge. -/
def Allows (node : SymmetricTspBranchNode E) (F : Finset E) : Prop :=
  node.required ⊆ F ∧ Disjoint node.forbidden F

/-- The root node before any branching decisions are imposed. -/
def root : SymmetricTspBranchNode E where
  required := ∅
  forbidden := ∅

/-- Compatibility with a branch-and-bound node is decidable from finite edge-set membership. -/
instance instDecidableAllows (node : SymmetricTspBranchNode E) : DecidablePred node.Allows := by
  intro F
  dsimp [Allows]
  infer_instance

/-- The members of a finite candidate family that are compatible with a branch-and-bound node. -/
def compatibleFamily
    (node : SymmetricTspBranchNode E)
    (candidates : Finset (Finset E)) : Finset (Finset E) :=
  candidates.filter node.Allows

/-- Membership in `node.compatibleFamily candidates` means belonging to the candidate family and
respecting the node's required/forbidden edge decisions. -/
@[simp] theorem mem_compatibleFamily_iff
    (node : SymmetricTspBranchNode E)
    (candidates : Finset (Finset E))
    {F : Finset E} :
    F ∈ node.compatibleFamily candidates ↔ F ∈ candidates ∧ node.Allows F := by
  simp [compatibleFamily]

/-- The child node obtained by forcing the branching edge into every descendant tour. -/
def includeChild (node : SymmetricTspBranchNode E) (e : E) : SymmetricTspBranchNode E where
  required := insert e node.required
  forbidden := node.forbidden

/-- The child node obtained by forbidding the branching edge in every descendant tour. -/
def excludeChild (node : SymmetricTspBranchNode E) (e : E) : SymmetricTspBranchNode E where
  required := node.required
  forbidden := insert e node.forbidden

@[simp] theorem allows_root {E : Type} (F : Finset E) :
    (root : SymmetricTspBranchNode E).Allows F := by
  simp [Allows, root]

@[simp] theorem allows_includeChild_iff
    (node : SymmetricTspBranchNode E)
    (e : E)
    (F : Finset E) :
    (node.includeChild e).Allows F ↔ e ∈ F ∧ node.Allows F := by
  constructor
  · rintro ⟨hrequired, hforbidden⟩
    refine ⟨hrequired (Finset.mem_insert_self e node.required), ?_⟩
    refine ⟨?_, hforbidden⟩
    intro x hx
    exact hrequired (Finset.mem_insert_of_mem hx)
  · rintro ⟨he, hnode⟩
    rcases hnode with ⟨hrequired, hforbidden⟩
    refine ⟨?_, hforbidden⟩
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact he
    · exact hrequired hx

@[simp] theorem allows_excludeChild_iff
    (node : SymmetricTspBranchNode E)
    (e : E)
    (F : Finset E) :
    (node.excludeChild e).Allows F ↔ e ∉ F ∧ node.Allows F := by
  constructor
  · rintro ⟨hrequired, hforbidden⟩
    have hdisjoint := Finset.disjoint_left.mp hforbidden
    refine ⟨?_, ⟨hrequired, ?_⟩⟩
    · intro he
      exact hdisjoint (Finset.mem_insert_self e node.forbidden) he
    · exact Finset.disjoint_left.mpr fun x hxF hx ↦ hdisjoint (Finset.mem_insert_of_mem hxF) hx
  · rintro ⟨he, hnode⟩
    rcases hnode with ⟨hrequired, hforbidden⟩
    have hdisjoint := Finset.disjoint_left.mp hforbidden
    refine ⟨hrequired, Finset.disjoint_left.mpr ?_⟩
    intro x hxF hx
    rcases Finset.mem_insert.mp hxF with rfl | hxF
    · exact he hx
    · exact hdisjoint hxF hx

/-- Branching on an edge partitions the compatible tours into the tours that use the edge and the
tours that avoid it; if the edge is already fixed, one child family is empty. -/
theorem compatibleFamily_eq_includeChild_union_excludeChild
    (tours : Finset (Finset E))
    (node : SymmetricTspBranchNode E)
    (e : E) :
    node.compatibleFamily tours =
      (node.includeChild e).compatibleFamily tours ∪
        (node.excludeChild e).compatibleFamily tours := by
  ext F
  by_cases heF : e ∈ F <;>
    simp [heF, and_comm]

/-- The root node is consistent, so it is a valid starting point for the branch-and-bound tree. -/
theorem root_consistent {E : Type} : (root : SymmetricTspBranchNode E).Consistent := by
  simp [Consistent, root]

end SymmetricTspBranchNode

open SymmetricTspBranchNode

variable {V : Type} [Fintype V] [DecidableEq V]

/-- The Lagrangian objective obtained from the 1-tree relaxation `(8.7)` by penalizing the degree
equations at all vertices except the distinguished root. -/
def one_tree_lagrangian_objective
    (root : V)
    (delta : V → Finset E)
    (c : E → ℝ)
    (lam : V → ℝ)
    (T : Finset E) : ℝ :=
  one_tree_cost c T +
    Finset.sum (Finset.univ.erase root) fun i ↦ lam i * (((delta i ∩ T).card : ℝ) - 2)

/-- The node lower bound obtained by minimizing the 1-tree Lagrangian objective over the
1-trees compatible with the current branching decisions. -/
noncomputable def one_tree_lagrangian_node_bound
    (root : V)
    (delta : V → Finset E)
    (one_trees : Finset (Finset E))
    (c : E → ℝ)
    (node : SymmetricTspBranchNode E)
    (lam : V → ℝ) : WithTop ℝ :=
  sInf
    ((fun T : Finset E ↦
        (one_tree_lagrangian_objective root delta c lam T : WithTop ℝ)) ''
      (↑(node.compatibleFamily one_trees) : Set (Finset E)))

/-- A node is fathomed by the 1-tree Lagrangian bound when the incumbent tour cost is already no
greater than the lower bound computed at that node. -/
def node_fathomed_by_one_tree_bound
    (root : V)
    (delta : V → Finset E)
    (one_trees : Finset (Finset E))
    (c : E → ℝ)
    (node : SymmetricTspBranchNode E)
    (lam : V → ℝ)
    (incumbent : ℝ) : Prop :=
  (incumbent : WithTop ℝ) ≤ one_tree_lagrangian_node_bound root delta one_trees c node lam

/-- Exercise 9.15. Every node-compatible tour has cost at least the node's 1-tree Lagrangian bound
once the tour family is contained in the 1-tree family and every tour satisfies the degree-two
equations away from the distinguished root. This is the correctness guarantee behind the
branch-and-bound node bound derived from the `1`-tree relaxation `(8.7)`. -/
theorem one_tree_lagrangian_node_bound_le_tour_cost
    (root : V)
    (delta : V → Finset E)
    (tours one_trees : Finset (Finset E))
    (c : E → ℝ)
    (node : SymmetricTspBranchNode E)
    (lam : V → ℝ)
    (htour_subset : tours ⊆ one_trees)
    (hdegree_two : ∀ T ∈ tours, ∀ i, i ≠ root → (delta i ∩ T).card = 2)
    {T : Finset E}
    (hT : T ∈ node.compatibleFamily tours) :
    one_tree_lagrangian_node_bound root delta one_trees c node lam ≤
      (((one_tree_cost c T : ℝ) : WithTop ℝ)) := by
  -- Unpack node compatibility so the tour membership and node feasibility are available separately.
  have hT_data : T ∈ tours ∧ node.Allows T := by
    simpa using hT
  have hT_tours : T ∈ tours := hT_data.1
  have hT_oneTrees : T ∈ node.compatibleFamily one_trees := by
    simpa using And.intro (htour_subset hT_tours) hT_data.2
  -- On a tour, the degree-two equations force every Lagrangian penalty term to vanish.
  have hpenalty :
      Finset.sum (Finset.univ.erase root)
        (fun i ↦ lam i * (((delta i ∩ T).card : ℝ) - 2)) = 0 := by
    refine Finset.sum_eq_zero ?_
    intro i hi
    have hi_ne : i ≠ root := (Finset.mem_erase.mp hi).1
    have hdeg : (((delta i ∩ T).card : ℝ) - 2) = 0 := by
      norm_num [hdegree_two T hT_tours i hi_ne]
    rw [hdeg]
    simp
  have hobjective :
      one_tree_lagrangian_objective root delta c lam T = one_tree_cost c T := by
    simp [one_tree_lagrangian_objective, hpenalty]
  -- Realizing the image defining the infimum at `T` gives the node lower bound inequality.
  have hbound :
      one_tree_lagrangian_node_bound root delta one_trees c node lam ≤
        (one_tree_lagrangian_objective root delta c lam T : WithTop ℝ) := by
    unfold one_tree_lagrangian_node_bound
    have himageFinite :
        (((fun S : Finset E ↦
            (one_tree_lagrangian_objective root delta c lam S : WithTop ℝ)) ''
          (↑(node.compatibleFamily one_trees) : Set (Finset E))) : Set (WithTop ℝ)).Finite := by
      exact (Finset.finite_toSet (node.compatibleFamily one_trees)).image _
    have himage :
        (one_tree_lagrangian_objective root delta c lam T : WithTop ℝ) ∈
          ((fun S : Finset E ↦
              (one_tree_lagrangian_objective root delta c lam S : WithTop ℝ)) ''
            (↑(node.compatibleFamily one_trees) : Set (Finset E))) :=
      Set.mem_image_of_mem _ hT_oneTrees
    exact csInf_le himageFinite.bddBelow himage
  -- Rewriting the realized objective value at the tour gives the desired cost bound.
  simpa [hobjective] using hbound

/-- A node-compatible `1`-tree solves the node subproblem for the chosen multiplier vector when it
belongs to the node-compatible family and attains the node's 1-tree Lagrangian bound. -/
def IsOptimalOneTreeLagrangianNodeSolution
    (root : V)
    (delta : V → Finset E)
    (one_trees : Finset (Finset E))
    (c : E → ℝ)
    (node : SymmetricTspBranchNode E)
    (lam : V → ℝ)
    (T : Finset E) : Prop :=
  T ∈ node.compatibleFamily one_trees ∧
    one_tree_lagrangian_node_bound root delta one_trees c node lam =
      (one_tree_lagrangian_objective root delta c lam T : WithTop ℝ)

namespace IsOptimalOneTreeLagrangianNodeSolution

theorem mem_compatibleFamily
    (root : V)
    (delta : V → Finset E)
    (one_trees : Finset (Finset E))
    (c : E → ℝ)
    {node : SymmetricTspBranchNode E}
    {lam : V → ℝ}
    {T : Finset E}
    (hT : IsOptimalOneTreeLagrangianNodeSolution root delta one_trees c node lam T) :
    T ∈ node.compatibleFamily one_trees :=
  hT.1

theorem bound_eq
    (root : V)
    (delta : V → Finset E)
    (one_trees : Finset (Finset E))
    (c : E → ℝ)
    {node : SymmetricTspBranchNode E}
    {lam : V → ℝ}
    {T : Finset E}
    (hT : IsOptimalOneTreeLagrangianNodeSolution root delta one_trees c node lam T) :
    one_tree_lagrangian_node_bound root delta one_trees c node lam =
      (one_tree_lagrangian_objective root delta c lam T : WithTop ℝ) :=
  hT.2

end IsOptimalOneTreeLagrangianNodeSolution

/-- An optimal node-compatible `1`-tree whose objective value is no less than the incumbent
certifies fathoming by the node's 1-tree Lagrangian lower bound. -/
theorem node_fathomed_by_one_tree_bound_of_isOptimalSolution
    (root : V)
    (delta : V → Finset E)
    (one_trees : Finset (Finset E))
    (c : E → ℝ)
    (node : SymmetricTspBranchNode E)
    (lam : V → ℝ)
    (T : Finset E)
    (incumbent : ℝ)
    (hoptimal : IsOptimalOneTreeLagrangianNodeSolution root delta one_trees c node lam T)
    (hincumbent :
      (incumbent : WithTop ℝ) ≤
        (one_tree_lagrangian_objective root delta c lam T : WithTop ℝ)) :
    node_fathomed_by_one_tree_bound root delta one_trees c node lam incumbent := by
  rw [node_fathomed_by_one_tree_bound,
    IsOptimalOneTreeLagrangianNodeSolution.bound_eq root delta one_trees c hoptimal]
  exact hincumbent

/-- Branch-and-bound step for Exercise 9.15. At a node for the symmetric traveling salesman
problem, one chooses a multiplier vector, evaluates the node's `1`-tree Lagrangian bound, fathoms
if the incumbent is already no greater than that bound, and otherwise branches on an edge not yet
fixed by the node into the include/exclude child nodes. -/
inductive OneTreeLagrangianBranchAndBoundStep
    (root : V)
    (delta : V → Finset E)
    (one_trees : Finset (Finset E))
    (c : E → ℝ)
    (incumbent : ℝ) :
    SymmetricTspBranchNode E → Prop
  /-- If the incumbent is no greater than the node's 1-tree Lagrangian lower bound, the node is
  fathomed. -/
  | fathom {node : SymmetricTspBranchNode E} {lam : V → ℝ}
      (hbounded : node_fathomed_by_one_tree_bound root delta one_trees c node lam incumbent) :
      OneTreeLagrangianBranchAndBoundStep root delta one_trees c incumbent node
  /-- Otherwise, after solving the node-compatible 1-tree Lagrangian subproblem for some
  multiplier vector, branch on an edge not yet fixed by the node. -/
  | branch {node : SymmetricTspBranchNode E} {lam : V → ℝ} {T : Finset E} {e : E}
      (hoptimal : IsOptimalOneTreeLagrangianNodeSolution root delta one_trees c node lam T)
      (hnot_fathomed :
        ¬ node_fathomed_by_one_tree_bound root delta one_trees c node lam incumbent)
      (hunfixed : e ∉ node.required ∪ node.forbidden) :
      OneTreeLagrangianBranchAndBoundStep root delta one_trees c incumbent node

end Exercise915

namespace SymmetricTspBranchNode
variable {E V : Type} [DecidableEq E] [Fintype V] [DecidableEq V]
variable (r : V) (δ : V → Finset E) (tours trees : Finset (Finset E)) (c : E → ℝ)
  (price : SymmetricTspBranchNode E → V → ℝ)

open Classical in
/-- Depth first search. The first child's tours are available for pruning
the second. Each branch consumes an edge. At a leaf test just the required set. -/
noncomputable def search : List E → SymmetricTspBranchNode E → Finset (Finset E) → Finset (Finset E)
  | [], node, found =>
    if node.required ∈ tours ∧ node.Allows node.required then insert node.required found else found
  | e :: rest, node, found =>
    if ∃ W ∈ found, node_fathomed_by_one_tree_bound r δ trees c node (price node) (one_tree_cost c W)
    then found
    else search rest (node.excludeChild e) (search rest (node.includeChild e) found)

/-- Old incumbents survive. Every compatible tour is matched or improved. -/
theorem search_spec (sub : tours ⊆ trees)
    (deg : ∀ T ∈ tours, ∀ i, i ≠ r → (δ i ∩ T).card = 2)
    (edges : List E) (node : SymmetricTspBranchNode E) (found : Finset (Finset E))
    (cover : ∀ e, e ∈ edges ∨ e ∈ node.required ∨ e ∈ node.forbidden)
    (feas : found ⊆ tours) :
    let out := search r δ tours trees c price edges node found
    found ⊆ out ∧ out ⊆ tours ∧
      ∀ T ∈ node.compatibleFamily tours, ∃ W ∈ out, one_tree_cost c W ≤ one_tree_cost c T := by
  classical
  induction edges generalizing node found with
  | nil =>
    have unique (T : Finset E) (hT : T ∈ node.compatibleFamily tours) : T = node.required := by
      obtain ⟨_,hreq,hfor⟩ := (mem_compatibleFamily_iff _ _).mp hT
      refine Finset.Subset.antisymm (fun e he => ?_) hreq
      rcases cover e with h|h|h
      · simp at h
      · exact h
      · exact (Finset.disjoint_left.mp hfor h he).elim
    rw [search]
    split
    · rename_i h
      refine ⟨Finset.subset_insert _ _, Finset.insert_subset h.1 feas, fun T hT => ?_⟩
      rw [unique T hT]
      exact ⟨_,Finset.mem_insert_self _ _,le_rfl⟩
    · rename_i h
      refine ⟨Finset.Subset.refl _,feas,fun T hT => ?_⟩
      rw [unique T hT] at hT
      exact (h ((mem_compatibleFamily_iff _ _).mp hT)).elim
  | cons e rest ih =>
    rw [search]
    split
    · rename_i h
      obtain ⟨W,hW,hb⟩ := h
      refine ⟨Finset.Subset.refl _,feas,fun T hT => ⟨W,hW,?_⟩⟩
      exact WithTop.coe_le_coe.mp (le_trans hb
        (one_tree_lagrangian_node_bound_le_tour_cost r δ tours trees c node (price node) sub deg hT))
    · have ha := ih (node.includeChild e) found (by
        intro f
        simp only [includeChild,Finset.mem_insert]
        have hf := cover f
        simp only [List.mem_cons] at hf
        tauto) feas
      have hb := ih (node.excludeChild e) _ (by
        intro f
        simp only [excludeChild,Finset.mem_insert]
        have hf := cover f
        simp only [List.mem_cons] at hf
        tauto) ha.2.1
      refine ⟨ha.1.trans hb.1,hb.2.1,fun T hT => ?_⟩
      rw [compatibleFamily_eq_includeChild_union_excludeChild tours node e] at hT
      rcases Finset.mem_union.mp hT with ht|ht
      · obtain ⟨W,hw,hl⟩ := ha.2.2 T ht
        exact ⟨W,hb.1 hw,hl⟩
      · exact hb.2.2 T ht

/-- Return precisely the cheapest tours retained by the search, or the
empty set if no tour exists. Real comparison uses the textbook order. -/
noncomputable def solve [Fintype E] : Finset (Finset E) :=
  let out := search r δ tours trees c price Finset.univ.toList root ∅
  out.filter fun T => ∀ W ∈ out, one_tree_cost c T ≤ one_tree_cost c W

theorem solve_spec [Fintype E] (sub : tours ⊆ trees)
    (deg : ∀ T ∈ tours, ∀ i, i ≠ r → (δ i ∩ T).card = 2) :
    let result := solve r δ tours trees c price
    (result.Nonempty ↔ tours.Nonempty) ∧
    ∀ T ∈ result, T ∈ tours ∧ ∀ W ∈ tours, one_tree_cost c T ≤ one_tree_cost c W := by
  let out := search r δ tours trees c price Finset.univ.toList root ∅
  have hs := search_spec r δ tours trees c price sub deg Finset.univ.toList root ∅
    (by simp) (Finset.empty_subset _)
  have dom (W : Finset E) (hw : W ∈ tours) : ∃ T ∈ out, one_tree_cost c T ≤ one_tree_cost c W :=
    hs.2.2 W (by simp [hw])
  constructor
  · constructor
    · rintro ⟨T,hT⟩
      exact ⟨T,hs.2.1 (Finset.mem_filter.mp hT).1⟩
    · rintro ⟨W,hw⟩
      obtain ⟨T,ht,_⟩ := dom W hw
      obtain ⟨U,hu,hmin⟩ := Finset.exists_min_image out (one_tree_cost c) ⟨T,ht⟩
      exact ⟨U,Finset.mem_filter.mpr ⟨hu,hmin⟩⟩
  · intro T hT
    obtain ⟨ht,hmin⟩ := Finset.mem_filter.mp hT
    refine ⟨hs.2.1 ht,fun W hw => ?_⟩
    obtain ⟨U,hu,h⟩ := dom W hw
    exact (hmin U hu).trans h

end SymmetricTspBranchNode

namespace Exercise915
open SymmetricTspBranchNode
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Actual incidence lists and induced edges of the input undirected graph. -/
def incident (v : V) : Finset G.edgeSet :=
  Finset.univ.filter fun e => v ∈ e.val.toFinset

def inside (T : Finset G.edgeSet) (S : Finset V) : Finset G.edgeSet :=
  T.filter fun e => e.val.toFinset ⊆ S

/-- Dantzig–Fulkerson–Johnson formulation. No root or 1-tree predicate occurs here. -/
def Tour (T : Finset G.edgeSet) : Prop :=
  (∀ v, (incident G v ∩ T).card = 2) ∧
  ∀ S : Finset V, S.Nonempty → S ≠ Finset.univ → (inside G T S).card < S.card

/-- The integer relaxation (8.7). The root-deleted edges satisfy the forest
inequalities, and their cardinality is forced by the two equalities. -/
def OneTree (r : V) (T : Finset G.edgeSet) : Prop :=
  (incident G r ∩ T).card = 2 ∧ T.card = Fintype.card V ∧
  ∀ S : Finset V, S.Nonempty → r ∉ S → (inside G T S).card < S.card

instance : DecidablePred (Tour G) := by
  intro T
  unfold Tour
  infer_instance

instance (r : V) : DecidablePred (OneTree G r) := by
  intro T
  unfold OneTree
  infer_instance

def tours := (Finset.univ : Finset (Finset G.edgeSet)).filter (Tour G)
def trees (r : V) := (Finset.univ : Finset (Finset G.edgeSet)).filter (OneTree G r)

@[simp] theorem mem_tours {T : Finset G.edgeSet} : T ∈ tours G ↔ Tour G T := by
  simp [tours]

@[simp] theorem mem_trees {T : Finset G.edgeSet} {r : V} : T ∈ trees G r ↔ OneTree G r T := by
  simp [trees]

theorem handshake (T : Finset G.edgeSet) :
    ∑ v, (incident G v ∩ T).card = T.card * 2 := by
  have he (v : V) : incident G v ∩ T = T.filter fun e => v ∈ e.val.toFinset := by
    ext e
    simp [incident, and_comm]
  simp_rw [he, Finset.card_filter]
  rw [Finset.sum_comm]
  calc
    _ = ∑ _e ∈ T, 2 := by
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [← Finset.card_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
      exact Sym2.card_toFinset_of_not_isDiag _ (G.not_isDiag_of_mem_edgeSet e.property)
    _ = _ := by simp

theorem tour_card {T : Finset G.edgeSet} (ht : Tour G T) : T.card = Fintype.card V := by
  have h := handshake G T
  simp_rw [ht.1] at h
  simp at h
  omega

theorem tour_relaxes (r : V) {T : Finset G.edgeSet} (ht : Tour G T) : OneTree G r T := by
  refine ⟨ht.1 r,tour_card G ht,fun S hs hr => ht.2 S hs ?_⟩
  rintro rfl
  exact hr (Finset.mem_univ r)

end Exercise915

namespace Exercise915
open SymmetricTspBranchNode
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
  (r : V) (c : G.edgeSet → ℝ) (u : SymmetricTspBranchNode G.edgeSet)

/-- Non-root edges have the tree cardinality and all the forest inequalities. -/
def SpanningTreeOffRoot (B : Finset G.edgeSet) : Prop :=
  Disjoint (incident G r) B ∧ B.card + 2 = Fintype.card V ∧
  ∀ S : Finset V, S.Nonempty → r ∉ S → (inside G B S).card < S.card

theorem split_tree (T : Finset G.edgeSet) :
    OneTree G r T ↔ (incident G r ∩ T).card = 2 ∧
      SpanningTreeOffRoot G r (T \ incident G r) := by
  have hi (S : Finset V) (hr : r ∉ S) :
      inside G (T \ incident G r) S = inside G T S := by
    ext e
    simp only [inside,Finset.mem_filter,Finset.mem_sdiff]
    exact ⟨fun a => ⟨a.1.1,a.2⟩,fun a => ⟨⟨a.1,fun h =>
      hr (a.2 (Finset.mem_filter.mp h).2)⟩,a.2⟩⟩
  have hc := Finset.card_sdiff_add_card_inter T (incident G r)
  rw [Finset.inter_comm] at hc
  constructor
  · rintro ⟨hd,ht,hs⟩
    refine ⟨hd,Finset.disjoint_left.mpr (fun _ h he => (Finset.mem_sdiff.mp he).2 h),by omega,fun S h hr => ?_⟩
    rw [hi S hr]
    exact hs S h hr
  · rintro ⟨hd,_,ht,hs⟩
    refine ⟨hd,by omega,fun S h hr => ?_⟩
    rw [← hi S hr]
    exact hs S h hr

/-- Enumerate the subproblem with fixed-in and fixed-out edges, then keep
all minima of (8.7). The sign convention of the old API is -λ. -/
noncomputable def subproblem (lam : V → ℝ) : Finset (Finset G.edgeSet) :=
  let pool := u.compatibleFamily (trees G r)
  let f := one_tree_lagrangian_objective r (incident G) c (-lam)
  pool.filter fun T => ∀ W ∈ pool, f T ≤ f W

theorem subproblem_nonempty (lam : V → ℝ) :
    (subproblem G r c u lam).Nonempty ↔ ∃ T, OneTree G r T ∧ u.Allows T := by
  constructor
  · rintro ⟨T,ht⟩
    exact ⟨T,by simpa using (Finset.mem_filter.mp ht).1⟩
  · rintro ⟨T,ht,hu⟩
    obtain ⟨U,hu',hm⟩ := Finset.exists_min_image (u.compatibleFamily (trees G r))
      (one_tree_lagrangian_objective r (incident G) c (-lam)) ⟨T,by simp [ht,hu]⟩
    exact ⟨U,Finset.mem_filter.mpr ⟨hu',hm⟩⟩

theorem subproblem_spec (lam : V → ℝ) {T : Finset G.edgeSet}
    (ht : T ∈ subproblem G r c u lam) :
    IsOptimalOneTreeLagrangianNodeSolution r (incident G) (trees G r) c u (-lam) T := by
  let pool := u.compatibleFamily (trees G r)
  let f := one_tree_lagrangian_objective r (incident G) c (-lam)
  let g := fun W => (f W : WithTop ℝ)
  obtain ⟨ht',hm⟩ := Finset.mem_filter.mp ht
  refine ⟨ht',?_⟩
  change sInf (g '' (pool : Set (Finset G.edgeSet))) = g T
  have hi : g T ∈ g '' (pool : Set (Finset G.edgeSet)) := ⟨T,ht',rfl⟩
  refine le_antisymm (csInf_le ((Finset.finite_toSet pool).image g).bddBelow hi)
    (le_csInf ⟨_,hi⟩ ?_)
  rintro _ ⟨W,hW,rfl⟩
  exact WithTop.coe_le_coe.mpr (hm W hW)

theorem node_bound (lam : V → ℝ) {T : Finset G.edgeSet}
    (ht : Tour G T) (ha : u.Allows T) :
    one_tree_lagrangian_node_bound r (incident G) (trees G r) c u (-lam) ≤
      (one_tree_cost c T : WithTop ℝ) := by
  apply one_tree_lagrangian_node_bound_le_tour_cost r (incident G) (tours G) (trees G r) c u (-lam)
  · exact fun _ h => (mem_trees G).mpr (tour_relaxes G r ((mem_tours G).mp h))
  · exact fun _ h i _ => ((mem_tours G).mp h).1 i
  · simp [ht,ha]

theorem objective_eq (lam : V → ℝ) (T : Finset G.edgeSet) :
    one_tree_lagrangian_objective r (incident G) c (-lam) T =
    (∑ e ∈ T, c e) + ∑ i ∈ Finset.univ.erase r, lam i * (2 - ((incident G i ∩ T).card : ℝ)) := by
  unfold one_tree_lagrangian_objective one_tree_cost
  congr 1
  exact Finset.sum_congr rfl fun i _ => by simp only [Pi.neg_apply]; ring

end Exercise915

namespace Exercise915
open SymmetricTspBranchNode
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
  (r : V) (c : G.edgeSet → ℝ) (prices : SymmetricTspBranchNode G.edgeSet → V → ℝ)

/-- Discard an infeasible relaxation, or a node whose minimum is already
matched. The second test compares real costs over two finite sets. -/
def close (u : SymmetricTspBranchNode G.edgeSet) (found : Finset (Finset G.edgeSet)) : Prop :=
  let best := subproblem G r c u (prices u)
  best = ∅ ∨ ∃ W ∈ found, ∃ B ∈ best,
    one_tree_cost c W ≤ one_tree_lagrangian_objective r (incident G) c (-(prices u)) B

theorem close_sound {u : SymmetricTspBranchNode G.edgeSet} {found : Finset (Finset G.edgeSet)}
    (hc : close G r c prices u found) {T : Finset G.edgeSet} (ht : Tour G T) (ha : u.Allows T) :
    ∃ W ∈ found, one_tree_cost c W ≤ one_tree_cost c T := by
  rcases hc with h | ⟨W,hw,B,hb,hl⟩
  · exact ((subproblem_nonempty G r c u (prices u)).mpr
      ⟨T,tour_relaxes G r ht,ha⟩).ne_empty h |>.elim
  · have h := node_bound G r c u (prices u) ht ha
    rw [(subproblem_spec G r c u (prices u) hb).2] at h
    exact ⟨W,hw,hl.trans (WithTop.coe_le_coe.mp h)⟩

open Classical in
/-- Only check the forced edge set at leaves. No list of tours is computed.
Each include subtree updates the incumbent pool of the exclude subtree. -/
noncomputable def visit : List G.edgeSet → SymmetricTspBranchNode G.edgeSet →
    Finset (Finset G.edgeSet) → Finset (Finset G.edgeSet)
  | [],u,found =>
    if Tour G u.required ∧ u.Allows u.required then insert u.required found else found
  | e :: es,u,found =>
    if close G r c prices u found then found
    else visit es (u.excludeChild e) (visit es (u.includeChild e) found)

theorem visit_spec (es : List G.edgeSet) (u : SymmetricTspBranchNode G.edgeSet)
    (found : Finset (Finset G.edgeSet))
    (cover : ∀ e, e ∈ es ∨ e ∈ u.required ∨ e ∈ u.forbidden)
    (feas : ∀ T ∈ found, Tour G T) :
    let out := visit G r c prices es u found
    found ⊆ out ∧ (∀ T ∈ out, Tour G T) ∧
      ∀ T, Tour G T → u.Allows T → ∃ W ∈ out, one_tree_cost c W ≤ one_tree_cost c T := by
  induction es generalizing u found with
  | nil =>
    have unique (T : Finset G.edgeSet) (ha : u.Allows T) : T = u.required := by
      refine Finset.Subset.antisymm (fun e he => ?_) ha.1
      rcases cover e with h|h|h
      · simp at h
      · exact h
      · exact (Finset.disjoint_left.mp ha.2 h he).elim
    rw [visit]
    split
    · rename_i h
      refine ⟨Finset.subset_insert _ _,?_,fun T _ ha => ?_⟩
      · intro T ht
        rcases Finset.mem_insert.mp ht with rfl|ht'
        · exact h.1
        · exact feas T ht'
      · rw [unique T ha]
        exact ⟨_,Finset.mem_insert_self _ _,le_rfl⟩
    · rename_i h
      refine ⟨Finset.Subset.refl _,feas,fun T ht ha => ?_⟩
      exact (h (unique T ha ▸ And.intro ht ha)).elim
  | cons e es ih =>
    rw [visit]
    split
    · rename_i h
      exact ⟨Finset.Subset.refl _,feas,fun _ => close_sound G r c prices h⟩
    · have h₁ := ih (u.includeChild e) found (by
        intro f
        have hf := cover f
        simp only [List.mem_cons] at hf
        simp only [includeChild,Finset.mem_insert]
        tauto) feas
      have h₂ := ih (u.excludeChild e) _ (by
        intro f
        have hf := cover f
        simp only [List.mem_cons] at hf
        simp only [excludeChild,Finset.mem_insert]
        tauto) h₁.2.1
      refine ⟨h₁.1.trans h₂.1,h₂.2.1,fun T ht ha => ?_⟩
      by_cases he : e ∈ T
      · obtain ⟨W,hw,hl⟩ := h₁.2.2 T ht (by simp [ha,he])
        exact ⟨W,h₂.1 hw,hl⟩
      · exact h₂.2.2 T ht (by simp [ha,he])

noncomputable def solve :=
  let out := visit G r c prices Finset.univ.toList root ∅
  out.filter fun T => ∀ W ∈ out, one_tree_cost c T ≤ one_tree_cost c W

theorem solve_spec :
    let out := solve G r c prices
    (out.Nonempty ↔ ∃ T, Tour G T) ∧
    ∀ T ∈ out, Tour G T ∧ ∀ W, Tour G W → one_tree_cost c T ≤ one_tree_cost c W := by
  let pool := visit G r c prices Finset.univ.toList root ∅
  have h := visit_spec G r c prices Finset.univ.toList root ∅ (by simp) (by simp)
  have dom (W) (hw : Tour G W) : ∃ T ∈ pool, one_tree_cost c T ≤ one_tree_cost c W :=
    h.2.2 W hw (allows_root W)
  constructor
  · constructor
    · rintro ⟨T,hT⟩
      exact ⟨T,h.2.1 T (Finset.mem_filter.mp hT).1⟩
    · rintro ⟨W,hw⟩
      obtain ⟨T,ht,_⟩ := dom W hw
      obtain ⟨U,hu,hmin⟩ := Finset.exists_min_image pool (one_tree_cost c) ⟨T,ht⟩
      exact ⟨U,Finset.mem_filter.mpr ⟨hu,hmin⟩⟩
  · intro T hT
    obtain ⟨ht,hmin⟩ := Finset.mem_filter.mp hT
    refine ⟨h.2.1 T ht,fun W hw => ?_⟩
    obtain ⟨U,hu,h'⟩ := dom W hw
    exact (hmin U hu).trans h'

end Exercise915

namespace Exercise915
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
  (c : G.edgeSet → ℝ)

/-- On the empty graph there is no cycle. For a nonempty vertex set evaluate
(8.7) at λ = 0, rooting the 1-trees at the first vertex. The more general
'solve' above supports changing the multipliers at every node. -/
noncomputable def solveGraph : Finset (Finset G.edgeSet) :=
  match (Finset.univ : Finset V).toList with
  | [] => ∅
  | r :: _ => solve G r c (fun _ _ => 0)

theorem solveGraph_spec :
    ((solveGraph G c).Nonempty ↔ Nonempty V ∧ ∃ T, Tour G T) ∧
    ∀ T ∈ solveGraph G c, Tour G T ∧ ∀ W, Tour G W → one_tree_cost c T ≤ one_tree_cost c W := by
  unfold solveGraph
  cases he : (Finset.univ : Finset V).toList with
  | nil =>
    have hn : ¬ Nonempty V := by
      rintro ⟨v⟩
      have hv : v ∈ (Finset.univ : Finset V).toList := by simp
      simp [he] at hv
    simp [hn]
  | cons r rs =>
    have hn : Nonempty V := ⟨r⟩
    simpa only [hn,true_and] using solve_spec G r c (fun _ _ => 0)
end Exercise915

namespace Exercise915.Rational
open SymmetricTspBranchNode
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
  (r : V) (c : G.edgeSet → ℚ)
  (prices : SymmetricTspBranchNode G.edgeSet → V → ℚ)

def cost (T : Finset G.edgeSet) : ℚ := ∑ e ∈ T, c e

def objective (lam : V → ℚ) (T : Finset G.edgeSet) : ℚ :=
  cost G c T + ∑ i ∈ Finset.univ.erase r, lam i * (2 - ((incident G i ∩ T).card : ℚ))

def bestTrees (u : SymmetricTspBranchNode G.edgeSet) (lam : V → ℚ) :=
  let pool := u.compatibleFamily (trees G r)
  pool.filter fun T => ∀ W ∈ pool, objective G r c lam T ≤ objective G r c lam W

def prune (u : SymmetricTspBranchNode G.edgeSet) (found : Finset (Finset G.edgeSet)) : Bool :=
  let best := bestTrees G r c u (prices u)
  decide (best = ∅ ∨ ∃ W ∈ found, ∃ B ∈ best, cost G c W ≤ objective G r c (prices u) B)

def visit : List G.edgeSet → SymmetricTspBranchNode G.edgeSet →
    Finset (Finset G.edgeSet) → Finset (Finset G.edgeSet)
  | [],u,found =>
    if Tour G u.required ∧ u.Allows u.required then insert u.required found else found
  | e :: es,u,found =>
    if prune G r c prices u found then found
    else visit es (u.excludeChild e) (visit es (u.includeChild e) found)

def realCost (e : G.edgeSet) : ℝ := c e
def realPrices (u : SymmetricTspBranchNode G.edgeSet) (v : V) : ℝ := prices u v

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem cost_cast (T : Finset G.edgeSet) :
    (cost G c T : ℝ) = one_tree_cost (realCost G c) T := by
  simp [cost,one_tree_cost,realCost]

theorem objective_cast (lam : V → ℚ) (T : Finset G.edgeSet) :
    ((objective G r c lam T : ℚ) : ℝ) = one_tree_lagrangian_objective r (incident G)
      (realCost G c) (-(fun i => (lam i : ℝ))) T := by
  rw [objective_eq]
  simp [objective,cost,realCost]

theorem bestTrees_eq (u : SymmetricTspBranchNode G.edgeSet) (lam : V → ℚ) :
    bestTrees G r c u lam =
      subproblem G r (realCost G c) u (fun i => (lam i : ℝ)) := by
  ext T
  simp only [bestTrees,subproblem,Finset.mem_filter,← objective_cast,Rat.cast_le]

theorem prune_iff (u : SymmetricTspBranchNode G.edgeSet) (found : Finset (Finset G.edgeSet)) :
    prune G r c prices u found = true ↔ close G r (realCost G c) (realPrices G prices) u found := by
  have he : realPrices G prices u = fun v => (prices u v : ℝ) := rfl
  simp only [prune,decide_eq_true_eq,close,he,← bestTrees_eq,← cost_cast,
    ← objective_cast,Rat.cast_le]

theorem visit_eq (es : List G.edgeSet) (u : SymmetricTspBranchNode G.edgeSet)
    (found : Finset (Finset G.edgeSet)) :
    visit G r c prices es u found =
      Exercise915.visit G r (realCost G c) (realPrices G prices) es u found := by
  induction es generalizing u found with
  | nil =>
    rw [visit,Exercise915.visit]
  | cons e es ih =>
    rw [visit,Exercise915.visit]
    simp only [ih]
    by_cases hp : prune G r c prices u found = true
    · rw [if_pos hp,if_pos ((prune_iff G r c prices u found).mp hp)]
    · rw [if_neg hp,if_neg (mt (prune_iff G r c prices u found).mpr hp)]
end Exercise915.Rational

namespace Exercise915.Rational
open SymmetricTspBranchNode
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
  (r : V) (c : G.edgeSet → ℚ) (prices : SymmetricTspBranchNode G.edgeSet → V → ℚ)

/-- Generate actual undirected edges from vertex labels. Both orientations
denote the same element of Sym2, so dedup keeps just one decision per edge. -/
def edges (vs : List V) : List G.edgeSet :=
  (vs.flatMap fun i => vs.filterMap fun j =>
    if h : G.Adj i j then some (⟨s(i,j),h⟩ : G.edgeSet) else none).dedup

omit [Fintype V] in
theorem edges_cover (vs : List V) (hv : ∀ v, v ∈ vs) (e : G.edgeSet) :
    e ∈ edges G vs := by
  rcases e with ⟨e,h⟩
  induction e using Sym2.ind with
  | _ i j =>
    have ha : G.Adj i j := h
    apply List.mem_dedup.mpr
    exact List.mem_flatMap.mpr ⟨i,hv i,List.mem_filterMap.mpr ⟨j,hv j,by simp [ha]⟩⟩

def solve (vs : List V) :=
  let out := visit G r c prices (edges G vs) root ∅
  out.filter fun T => ∀ W ∈ out, cost G c T ≤ cost G c W

theorem solve_spec (vs : List V) (hv : ∀ v, v ∈ vs) :
    let result := solve G r c prices vs
    (result.Nonempty ↔ ∃ T, Tour G T) ∧
    ∀ T ∈ result, Tour G T ∧ ∀ W, Tour G W →
      one_tree_cost (realCost G c) T ≤ one_tree_cost (realCost G c) W := by
  let pool := visit G r c prices (edges G vs) root ∅
  have h := Exercise915.visit_spec G r (realCost G c) (realPrices G prices) (edges G vs)
    root ∅ (fun e => Or.inl (edges_cover G vs hv e)) (by simp)
  rw [← visit_eq] at h
  have dom (W) (hw : Tour G W) : ∃ T ∈ pool, cost G c T ≤ cost G c W := by
    obtain ⟨T,ht,hle⟩ := h.2.2 W hw (allows_root W)
    exact ⟨T,ht,by simpa only [← cost_cast,Rat.cast_le] using hle⟩
  constructor
  · constructor
    · rintro ⟨T,hT⟩
      exact ⟨T,h.2.1 T (Finset.mem_filter.mp hT).1⟩
    · rintro ⟨W,hw⟩
      obtain ⟨T,ht,_⟩ := dom W hw
      obtain ⟨U,hu,hmin⟩ := Finset.exists_min_image pool (cost G c) ⟨T,ht⟩
      exact ⟨U,Finset.mem_filter.mpr ⟨hu,hmin⟩⟩
  · intro T hT
    obtain ⟨ht,hmin⟩ := Finset.mem_filter.mp hT
    refine ⟨h.2.1 T ht,fun W hw => ?_⟩
    obtain ⟨U,hu,h'⟩ := dom W hw
    rw [← cost_cast,← cost_cast]
    exact Rat.cast_le.mpr ((hmin U hu).trans h')
end Exercise915.Rational

namespace Exercise915.Rational
variable {V : Type} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
  (c : G.edgeSet → ℚ)

/-- Use the vertex order only for choosing the root and listing the edges.
The rational default evaluates (8.7) at zero. -/
def solveGraph : Finset (Finset G.edgeSet) :=
  match (Finset.univ : Finset V).sort (· ≤ ·) with
  | [] => ∅
  | r :: vs => solve G r c (fun _ _ => 0) (r :: vs)

theorem solveGraph_spec :
    ((solveGraph G c).Nonempty ↔ Nonempty V ∧ ∃ T, Tour G T) ∧
    ∀ T ∈ solveGraph G c, Tour G T ∧ ∀ W, Tour G W →
      one_tree_cost (realCost G c) T ≤ one_tree_cost (realCost G c) W := by
  have hv (v : V) : v ∈ (Finset.univ : Finset V).sort (· ≤ ·) := by simp
  unfold solveGraph
  cases he : (Finset.univ : Finset V).sort (· ≤ ·) with
  | nil =>
    have hn : ¬ Nonempty V := by
      rintro ⟨v⟩
      have := hv v
      simp [he] at this
    simp [hn]
  | cons r vs =>
    have hn : Nonempty V := ⟨r⟩
    simpa only [hn,true_and] using solve_spec G r c (fun _ _ => 0) (r :: vs)
      (fun v => by rw [← he]; exact hv v)

end Exercise915.Rational
