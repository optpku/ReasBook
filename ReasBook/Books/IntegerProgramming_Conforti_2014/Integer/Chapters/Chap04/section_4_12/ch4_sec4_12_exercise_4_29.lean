/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap04.section_4_12.ch4_sec4_12_exercise_4_21
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap04.section_4_7.ch4_sec4_7_example_4_28
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap04.section_4_4_1.ch4_sec4_4_1_theorem_4_20
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap04.section_4_12.ch4_sec4_12_exercise_4_28
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap04.section_4_4_3.ch4_sec4_4_3_definition_4_4_3_extra_1

-- Declarations for this item will be appended below by the statement pipeline.

noncomputable section

open SimpleGraph
open SimpleGraph.Subgraph (matching_verts_ncard_eq_two_mul_edgeSet_ncard)
open SimpleGraph.Subgraph.IsMatching (subgraphOfAdj)
open scoped BigOperators

attribute [local instance] Classical.propDecidable

-- Primary domain: finite graph matching / edge-cover polytopes.
-- Core/canonical owners reused below: `SimpleGraph.Subgraph.IsEdgeCover`,
-- `SimpleGraph.Subgraph.IsMinimumCardinalityEdgeCover`, `subgraphIncidenceVector`,
-- `SimpleGraph.incidenceFinset`, and `Subgraph.exists_isMaximumCardinalityMatching`.
-- Semantic search note: `lean_leansearch` returned no reusable edge-cover-polytope owner, so
-- this file keeps the local owner and uses the imported Chapter 4 notation `E[G] S` and `δ[G] S`
-- for the odd-set strengthening required by the source.

section Exercise_4_29

variable {V : Type u}

namespace SimpleGraph

/-- Retain the qualified name for the edge-family subgraph of Exercise 4.17. -/
abbrev edgeFamilySubgraph (G : SimpleGraph V) (F : Set G.edgeSet) : G.Subgraph :=
  _root_.edgeFamilySubgraph G F

lemma edgeFamilySubgraph_edgeSet (G : SimpleGraph V) (F : Set G.edgeSet) :
    (SimpleGraph.edgeFamilySubgraph G F).edgeSet = ((↑) '' F : Set (Sym2 V)) :=
  _root_.edgeFamilySubgraph_edgeSet G F

end SimpleGraph

section Polytope

variable (G : SimpleGraph V) [Fintype V]

local instance exercise429DecidableEq : DecidableEq V := Classical.decEq V
local instance exercise429DecidableAdj : DecidableRel G.Adj := Classical.decRel G.Adj

/-- The edge-cover polytope is the convex hull of the incidence vectors of the edge covers of
`G`. -/
def edge_cover_polytope : Set (G.edgeSet → ℝ) :=
  convexHull ℝ {x | ∃ C : G.Subgraph, C.IsEdgeCover ∧ x = G.subgraphIncidenceVector ℝ C}

/-- The polyhedron given by the standard box and vertex-incidence description of the edge-cover
polytope together with the odd-set inequalities needed for perfection. -/
def edge_cover_perfect_formulation : Set (G.edgeSet → ℝ) :=
  fun x ↦
    (∀ e : G.edgeSet, 0 ≤ x e ∧ x e ≤ 1) ∧
      (∀ v : V,
        1 ≤ (Finset.univ.filter
          fun e : G.edgeSet ↦ (e : Sym2 V) ∈ G.incidenceFinset v).sum x) ∧
      ∀ S : Set V, Odd S.ncard →
        ((S.ncard : ℝ) + 1) / 2 ≤ (E[G] S).sum x + (δ[G] S).sum x

end Polytope

section MinimumEdgeCover

variable (G : SimpleGraph V) [Finite V]

/-- Helper for Exercise 4.29: a matching saturates exactly two vertices per chosen edge. -/
lemma ncard_verts_eq_two_mul_ncard_edgeSet_of_isMatching {M : G.Subgraph} (hM : M.IsMatching) :
    M.verts.ncard = 2 * M.edgeSet.ncard := by
  simpa using matching_verts_ncard_eq_two_mul_edgeSet_ncard hM

/-- Helper for Exercise 4.29: once the ambient graph has no isolated vertices, every unmatched
vertex can be assigned an incident edge of `G`. -/
private noncomputable def completionEdge (M : G.Subgraph)
    (hNoIsolated : ∀ v : V, ∃ w : V, G.Adj v w) :
    {v // v ∉ M.verts} → G.edgeSet := fun u ↦
  let w := Classical.choose (hNoIsolated u)
  ⟨s((u : V), w), (G.mem_edgeSet).2 (Classical.choose_spec (hNoIsolated u))⟩

/-- Helper for Exercise 4.29: the chosen completion edge is incident to the unmatched vertex it
was selected for. -/
private lemma mem_completionEdge (M : G.Subgraph)
    {hNoIsolated : ∀ v : V, ∃ w : V, G.Adj v w} (u : {v // v ∉ M.verts}) :
    (u : V) ∈ ((completionEdge G M hNoIsolated u : G.edgeSet) : Sym2 V) := by
  -- The completion edge is defined as the chosen incident edge at `u`.
  simp [completionEdge]

/-- Helper for Exercise 4.29: the edge family obtained by keeping `M` and adjoining one chosen
incident edge for every unmatched vertex still lies in `G.edgeSet`. -/
private lemma completion_edge_family_subset_edgeSet {M : G.Subgraph}
    (hNoIsolated : ∀ v : V, ∃ w : V, G.Adj v w) :
    M.edgeSet ∪ Set.range
        (fun u : {v // v ∉ M.verts} ↦
          ((completionEdge G M hNoIsolated u : G.edgeSet) : Sym2 V)) ⊆
      G.edgeSet := by
  intro e he
  rcases he with heM | ⟨u, rfl⟩
  · exact M.edgeSet_subset heM
  · exact (completionEdge G M hNoIsolated u).property

/-- Helper for Exercise 4.29: an arbitrary completion family on the unmatched vertices of `M`
still defines edges of `G`. -/
private lemma chosen_completion_edge_family_subset_edgeSet {M : G.Subgraph}
    {f : {v // v ∉ M.verts} → G.edgeSet} :
    M.edgeSet ∪ Set.range (fun u ↦ (f u : Sym2 V)) ⊆ G.edgeSet := by
  -- Route correction: parameterize the completion family by the chosen outside edges, so the
  -- minimum-case comparison subgraph is explicit and transport-stable.
  intro e he
  rcases he with heM | ⟨u, rfl⟩
  · exact M.edgeSet_subset heM
  · exact (f u).property

/-- Helper for Exercise 4.29: the arbitrary completion family defines a subgraph of `G` via
`fromEdgeSet`. -/
private lemma chosen_completion_edge_family_fromEdgeSet_le {M : G.Subgraph}
    {f : {v // v ∉ M.verts} → G.edgeSet} :
    SimpleGraph.fromEdgeSet
        (M.edgeSet ∪ Set.range (fun u ↦ (f u : Sym2 V))) ≤
      G := by
  -- Every chosen edge already lies in the ambient edge set of `G`.
  rw [SimpleGraph.fromEdgeSet_le]
  intro e he
  exact chosen_completion_edge_family_subset_edgeSet G he.1

/-- Helper for Exercise 4.29: the arbitrary completion subgraph has the expected edge set. -/
private lemma chosen_completion_subgraph_edgeSet_eq {M : G.Subgraph}
    {f : {v // v ∉ M.verts} → G.edgeSet} :
    (G.toSubgraph
        (SimpleGraph.fromEdgeSet (M.edgeSet ∪ Set.range (fun u ↦ (f u : Sym2 V))))
        (chosen_completion_edge_family_fromEdgeSet_le G)).edgeSet =
      M.edgeSet ∪ Set.range (fun u ↦ (f u : Sym2 V)) := by
  -- The arbitrary completion family is already disjoint from the diagonal inside `G.edgeSet`.
  change
    (SimpleGraph.fromEdgeSet
      (M.edgeSet ∪ Set.range (fun u ↦ (f u : Sym2 V)))).edgeSet =
        M.edgeSet ∪ Set.range (fun u ↦ (f u : Sym2 V))
  rw [SimpleGraph.edgeSet_fromEdgeSet]
  ext e
  constructor
  · intro he
    exact he.1
  · intro he
    refine ⟨he, ?_⟩
    exact G.edgeSet_subset_compl_diagSet
      (chosen_completion_edge_family_subset_edgeSet G he)

/-- Helper for Exercise 4.29: adjoining an arbitrary incident edge for each unmatched vertex of a
matching produces an edge cover. -/
private lemma chosen_completion_subgraph_isEdgeCover_of_isMatching {M : G.Subgraph}
    (hM : M.IsMatching) {f : {v // v ∉ M.verts} → G.edgeSet}
    (hf_inc : ∀ u, (u : V) ∈ (f u : Sym2 V)) :
    (G.toSubgraph
        (SimpleGraph.fromEdgeSet (M.edgeSet ∪ Set.range (fun u ↦ (f u : Sym2 V))))
        (chosen_completion_edge_family_fromEdgeSet_le G)).IsEdgeCover :=
    by
  -- The completion theorem from Exercise 4.21 applies directly to the arbitrary chosen family.
  refine hM.isEdgeCover_of_completion
      hf_inc
      (chosen_completion_subgraph_edgeSet_eq G)

/-- Helper for Exercise 4.29: the completion edge family defines a subgraph of `G` via
`fromEdgeSet`. -/
private lemma completion_edge_family_fromEdgeSet_le {M : G.Subgraph}
    (hNoIsolated : ∀ v : V, ∃ w : V, G.Adj v w) :
    SimpleGraph.fromEdgeSet
        (M.edgeSet ∪ Set.range
          (fun u : {v // v ∉ M.verts} ↦
            ((completionEdge G M hNoIsolated u : G.edgeSet) : Sym2 V))) ≤
      G := by
  -- This is the canonical arbitrary-family completion specialized to `completionEdge`.
  let f : {v // v ∉ M.verts} → G.edgeSet := completionEdge G M hNoIsolated
  simpa using
    (chosen_completion_edge_family_fromEdgeSet_le G :
      SimpleGraph.fromEdgeSet
          (M.edgeSet ∪ Set.range (fun u ↦ (f u : Sym2 V))) ≤
        G)

/-- Helper for Exercise 4.29: the completion subgraph has exactly the expected edge set. -/
private lemma completion_subgraph_edgeSet_eq {M : G.Subgraph}
    (hNoIsolated : ∀ v : V, ∃ w : V, G.Adj v w) :
    (G.toSubgraph
        (SimpleGraph.fromEdgeSet
          (M.edgeSet ∪ Set.range
            (fun u : {v // v ∉ M.verts} ↦
              ((completionEdge G M hNoIsolated u : G.edgeSet) : Sym2 V))))
        (completion_edge_family_fromEdgeSet_le G hNoIsolated)).edgeSet =
      M.edgeSet ∪ Set.range
        (fun u : {v // v ∉ M.verts} ↦
          ((completionEdge G M hNoIsolated u : G.edgeSet) : Sym2 V)) := by
  -- This is the arbitrary-family edge-set identity specialized to `completionEdge`.
  let f : {v // v ∉ M.verts} → G.edgeSet := completionEdge G M hNoIsolated
  simpa using
    (chosen_completion_subgraph_edgeSet_eq G :
      (G.toSubgraph
          (SimpleGraph.fromEdgeSet (M.edgeSet ∪ Set.range (fun u ↦ (f u : Sym2 V))))
          (chosen_completion_edge_family_fromEdgeSet_le G)).edgeSet =
        M.edgeSet ∪ Set.range (fun u ↦ (f u : Sym2 V)))

/-- Helper for Exercise 4.29: completing a matching by one chosen edge at each unmatched vertex
produces an edge cover of `G`. -/
private lemma completion_subgraph_isEdgeCover_of_isMatching {M : G.Subgraph} (hM : M.IsMatching)
    (hNoIsolated : ∀ v : V, ∃ w : V, G.Adj v w) :
    (G.toSubgraph
        (SimpleGraph.fromEdgeSet
          (M.edgeSet ∪ Set.range
            (fun u : {v // v ∉ M.verts} ↦
              ((completionEdge G M hNoIsolated u : G.edgeSet) : Sym2 V))))
        (completion_edge_family_fromEdgeSet_le G hNoIsolated)).IsEdgeCover := by
  -- This is the arbitrary-family edge-cover construction specialized to `completionEdge`.
  let f : {v // v ∉ M.verts} → G.edgeSet := completionEdge G M hNoIsolated
  have hf_inc : ∀ u, (u : V) ∈ (f u : Sym2 V) := by
    intro u
    simpa [f] using mem_completionEdge G M u
  simpa using
    (chosen_completion_subgraph_isEdgeCover_of_isMatching G hM hf_inc)

/-- Helper for Exercise 4.29: any completion of a matching uses at most `|V| - |M|` edges. -/
lemma completion_edge_cover_ncard_le_of_isMatching
    {M C : G.Subgraph} (hM : M.IsMatching)
    {f : {v // v ∉ M.verts} → G.edgeSet}
    (hC : C.edgeSet = M.edgeSet ∪ Set.range fun u ↦ (f u : Sym2 V)) :
    C.edgeSet.ncard ≤ Nat.card V - M.edgeSet.ncard := by
  -- Count the completion edges by the unmatched vertices that chose them, then use the matching
  -- identity `|verts(M)| = 2|M|`.
  have hUnion :
      C.edgeSet.ncard ≤
        M.edgeSet.ncard + (Set.range fun u : {v // v ∉ M.verts} ↦ (f u : Sym2 V)).ncard := by
    rw [hC]
    exact Set.ncard_union_le _ _
  have hRange :
      (Set.range fun u : {v // v ∉ M.verts} ↦ (f u : Sym2 V)).ncard ≤
        Nat.card {v // v ∉ M.verts} := by
    have hImage :
        ((fun u : {v // v ∉ M.verts} ↦ (f u : Sym2 V)) ''
            (Set.univ : Set {v // v ∉ M.verts})).ncard ≤
          (Set.univ : Set {v // v ∉ M.verts}).ncard :=
      Set.ncard_image_le
    simpa [Set.image_univ, Nat.card_coe_set_eq] using hImage
  have hVerts : M.verts.ncard = 2 * M.edgeSet.ncard :=
    ncard_verts_eq_two_mul_ncard_edgeSet_of_isMatching G hM
  have hFinal :
      M.edgeSet.ncard + Nat.card {v // v ∉ M.verts} ≤ Nat.card V - M.edgeSet.ncard := by
    have hFinal' :
        M.edgeSet.ncard + (M.vertsᶜ).ncard ≤ Nat.card V - M.edgeSet.ncard := by
      have hVertsLe : 2 * M.edgeSet.ncard ≤ Nat.card V := by
        have hVertsLe' : M.verts.ncard ≤ Nat.card V := by
          simpa using Set.ncard_le_ncard M.verts.subset_univ
        rw [← hVerts]
        exact hVertsLe'
      rw [Set.ncard_compl, hVerts]
      omega
    change M.edgeSet.ncard + (M.vertsᶜ).ncard ≤ Nat.card V - M.edgeSet.ncard
    exact hFinal'
  calc
    C.edgeSet.ncard ≤
        M.edgeSet.ncard + (Set.range fun u : {v // v ∉ M.verts} ↦ (f u : Sym2 V)).ncard :=
      hUnion
    _ ≤ M.edgeSet.ncard + Nat.card {v // v ∉ M.verts} :=
      Nat.add_le_add_left hRange M.edgeSet.ncard
    _ ≤ Nat.card V - M.edgeSet.ncard := hFinal

/-- Helper for Exercise 4.29: once an edge of `C` is identified with `s(u, v)`, membership in
`C.edgeSet` can be read as the concrete adjacency `C.Adj u v`. -/
lemma adj_of_edge_eq_of_mem_edgeSet {C : G.Subgraph} {e : Sym2 V} (he : e ∈ C.edgeSet)
    {u v : V} (huv : s(u, v) = e) : C.Adj u v := by
  -- Route correction: endpoint membership alone does not determine the adjacency, so we first
  -- rewrite the abstract edge as the concrete unordered pair `s(u, v)`.
  rw [← huv] at he
  exact (Subgraph.mem_edgeSet).1 he

/-- Helper for Exercise 4.29: a vertex not covered by the internal matching of `C` must be covered
by an edge of `C` that lies outside that matching. -/
lemma unmatched_vertex_has_covering_edge_outside_internal_matching
    {C : G.Subgraph} (hC : C.IsEdgeCover) {N : C.coe.Subgraph}
    (u : {v // v ∉ (Subgraph.coeSubgraph N).verts}) :
    ∃ e ∈ C.edgeSet \ (Subgraph.coeSubgraph N).edgeSet, (u : V) ∈ e := by
  -- Because `C` is an edge cover, the unmatched vertex lies on some edge of `C`.
  have huSupport : (u : V) ∈ C.support := by
    rw [hC]
    simp
  rcases (Subgraph.mem_support C).1 huSupport with ⟨w, huw⟩
  refine ⟨s((u : V), w), ?_, ?_⟩
  · refine ⟨(Subgraph.mem_edgeSet).2 huw, ?_⟩
    intro hNedge
    -- If that same edge belonged to the internal matching, `u` would already be matched there.
    have huN : (u : V) ∈ (Subgraph.coeSubgraph N).verts :=
      (Subgraph.coeSubgraph N).edge_vert ((Subgraph.mem_edgeSet).1 hNedge)
    exact u.property huN
  · simp

/-- Helper for Exercise 4.29: adjoining a concrete outside edge with two unmatched endpoints to an
internal matching of `C` produces a strictly larger matching of `C.coe`. -/
lemma augment_internal_matching_with_concrete_outside_edge
    {C : G.Subgraph} {N : C.coe.Subgraph} (hN : N.IsMatching)
    {u v : V} (huv : u ≠ v)
    (huN : u ∉ (Subgraph.coeSubgraph N).verts)
    (hvN : v ∉ (Subgraph.coeSubgraph N).verts)
    (he : s(u, v) ∈ C.edgeSet \ (Subgraph.coeSubgraph N).edgeSet) :
    ∃ N' : C.coe.Subgraph, N'.IsMatching ∧ N.edgeSet.ncard < N'.edgeSet.ncard := by
  -- Route correction: package the coercions once by turning the concrete outside edge `s(u, v)`
  -- into the one-edge subgraph of `C.coe`.
  have hadj : C.Adj u v := (Subgraph.mem_edgeSet).1 he.1
  let uC : C.verts := ⟨u, C.edge_vert hadj⟩
  let vC : C.verts := ⟨v, C.edge_vert hadj.symm⟩
  have hadjC : C.coe.Adj uC vC := by
    simpa [uC, vC] using hadj
  let K : C.coe.Subgraph := C.coe.subgraphOfAdj hadjC
  have hK : K.IsMatching := subgraphOfAdj hadjC
  have hdisj : Disjoint N.support K.support := by
    -- The new edge uses exactly the two unmatched endpoints, so its support misses `N.support`.
    rw [hN.support_eq_verts, Set.disjoint_left]
    intro x hx hxK
    have hxK' : x = uC ∨ x = vC := by
      simpa [K, SimpleGraph.support_subgraphOfAdj] using hxK
    rcases hxK' with rfl | rfl
    · exact huN (by
        refine ⟨uC, ?_⟩
        simpa [uC] using hx)
    · exact hvN (by
        refine ⟨vC, ?_⟩
        simpa [vC] using hx)
  have hfresh : s(uC, vC) ∉ N.edgeSet := by
    -- Freshness is read on global edges by mapping `N.edgeSet` through `coeSubgraph`.
    intro hEdge
    have hGlobal : s(u, v) ∈ (Subgraph.coeSubgraph N).edgeSet := by
      rw [Subgraph.edgeSet_map]
      refine ⟨s(uC, vC), hEdge, ?_⟩
      simp [uC, vC]
    exact he.2 hGlobal
  let N' : C.coe.Subgraph := N ⊔ K
  have hN' : N'.IsMatching := hN.sup hK hdisj
  have hSubset : N.edgeSet ⊂ N'.edgeSet := by
    refine ⟨Subgraph.edgeSet_mono le_sup_left, ?_⟩
    intro hEq
    have hNew : s(uC, vC) ∈ N'.edgeSet := by
      have hKedge : s(uC, vC) ∈ K.edgeSet := by
        simp [K,SimpleGraph.edgeSet_subgraphOfAdj]
      exact (Subgraph.edgeSet_mono le_sup_right) hKedge
    exact hfresh (hEq hNew)
  refine ⟨N', hN', ?_⟩
  -- A proper edge-set enlargement gives the strict cardinality increase.
  exact Set.ncard_lt_ncard hSubset

/-- Helper for Exercise 4.29: an outside edge of `C` cannot have two distinct endpoints unmatched
by an internal maximum matching. -/
lemma two_unmatched_vertices_on_concrete_outside_edge_eq
    {C : G.Subgraph} {N : C.coe.Subgraph} (hN : N.IsMaximumCardinalityMatching)
    {u v : V} (huv : u ≠ v)
    (huN : u ∉ (Subgraph.coeSubgraph N).verts)
    (hvN : v ∉ (Subgraph.coeSubgraph N).verts)
    (he : s(u, v) ∈ C.edgeSet \ (Subgraph.coeSubgraph N).edgeSet) : False := by
  -- A concrete outside edge with two unmatched endpoints would enlarge the internal matching.
  rcases augment_internal_matching_with_concrete_outside_edge
      G hN.isMatching huv huN hvN he with ⟨N', hN', hlt⟩
  exact Nat.not_lt_of_ge (hN.maximum N' hN') hlt

/-- Helper for Exercise 4.29: the chosen covering edge for each unmatched vertex is injective once
two-unmatched-endpoint outside edges are ruled out. -/
lemma covering_edge_choice_injective
    {C : G.Subgraph} {N : C.coe.Subgraph} (hN : N.IsMaximumCardinalityMatching)
    {f : {x // x ∉ (Subgraph.coeSubgraph N).verts} → G.edgeSet}
    (hf_out : ∀ u, (f u : Sym2 V) ∈ C.edgeSet \ (Subgraph.coeSubgraph N).edgeSet)
    (hf_inc : ∀ u, (u : V) ∈ (f u : Sym2 V)) :
    Function.Injective f := by
  intro u v huv
  apply Subtype.ext
  by_contra huv_ne
  -- The common covering edge contains both endpoints, so it must be the concrete edge `s(u, v)`.
  have hmem :
      (u : V) ∈ ((f u : G.edgeSet) : Sym2 V) ∧
        (v : V) ∈ ((f u : G.edgeSet) : Sym2 V) := by
    refine ⟨hf_inc u, ?_⟩
    simpa [huv] using hf_inc v
  have hEdgeEq : ((f u : G.edgeSet) : Sym2 V) = s((u : V), (v : V)) :=
    (Sym2.mem_and_mem_iff huv_ne).mp hmem
  have hOutside : s((u : V), (v : V)) ∈ C.edgeSet \ (Subgraph.coeSubgraph N).edgeSet := by
    simpa [hEdgeEq] using hf_out u
  exact two_unmatched_vertices_on_concrete_outside_edge_eq
    G hN huv_ne u.property v.property hOutside

/-- Helper for Exercise 4.29: every edge cover is at least as large as the Gallai lower bound
coming from an internal maximum matching. -/
lemma edge_cover_card_ge_nat_card_sub_internal_maximum_matching
    {C : G.Subgraph} (hC : C.IsEdgeCover) {N : C.coe.Subgraph}
    (hN : N.IsMaximumCardinalityMatching) :
    Nat.card V - (Subgraph.coeSubgraph N).edgeSet.ncard ≤ C.edgeSet.ncard := by
  -- Route correction: the lower bound now goes through the explicit covering-edge map from
  -- unmatched vertices into `C.edgeSet \ (Subgraph.coeSubgraph N).edgeSet`.
  classical
  let f : {v // v ∉ (Subgraph.coeSubgraph N).verts} → G.edgeSet := fun u ↦
    ⟨Classical.choose
        (unmatched_vertex_has_covering_edge_outside_internal_matching
          G hC u),
      C.edgeSet_subset
        (Classical.choose_spec
          (unmatched_vertex_has_covering_edge_outside_internal_matching
            G hC u)).1.1⟩
  have hf_out : ∀ u, (f u : Sym2 V) ∈ C.edgeSet \ (Subgraph.coeSubgraph N).edgeSet := by
    intro u
    exact (Classical.choose_spec
      (unmatched_vertex_has_covering_edge_outside_internal_matching
        G hC u)).1
  have hf_inc : ∀ u, (u : V) ∈ (f u : Sym2 V) := by
    intro u
    exact (Classical.choose_spec
      (unmatched_vertex_has_covering_edge_outside_internal_matching
        G hC u)).2
  have hf_inj : Function.Injective f :=
    covering_edge_choice_injective G hN hf_out hf_inc
  have hRangeSubset :
      Set.range (fun u : {v // v ∉ (Subgraph.coeSubgraph N).verts} ↦ (f u : Sym2 V)) ⊆
        C.edgeSet \ (Subgraph.coeSubgraph N).edgeSet := by
    rintro e ⟨u, rfl⟩
    exact hf_out u
  have hRangeCard :
      (Set.range fun u : {v // v ∉ (Subgraph.coeSubgraph N).verts} ↦ (f u : Sym2 V)).ncard =
        Nat.card {v // v ∉ (Subgraph.coeSubgraph N).verts} := by
    exact Set.ncard_range_of_injective (Subtype.val_injective.comp hf_inj)
  have hRangeLe :
      Nat.card {v // v ∉ (Subgraph.coeSubgraph N).verts} ≤
        (C.edgeSet \ (Subgraph.coeSubgraph N).edgeSet).ncard := by
    rw [← hRangeCard]
    exact Set.ncard_le_ncard hRangeSubset
  have hVerts :
      (Subgraph.coeSubgraph N).verts.ncard =
        2 * (Subgraph.coeSubgraph N).edgeSet.ncard :=
    ncard_verts_eq_two_mul_ncard_edgeSet_of_isMatching G hN.isMatching.coeSubgraph
  have hCompl :
      Nat.card {v // v ∉ (Subgraph.coeSubgraph N).verts} =
        Nat.card V - 2 * (Subgraph.coeSubgraph N).edgeSet.ncard := by
    classical
    let N₀ : G.Subgraph := Subgraph.coeSubgraph N
    letI : Fintype V := Fintype.ofFinite V
    letI : Fintype N₀.verts := Fintype.ofFinite N₀.verts
    calc
      Nat.card {v // v ∉ N₀.verts} = Nat.card V - Nat.card N₀.verts := by
        rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
        exact Fintype.card_subtype_compl fun v : V ↦ v ∈ N₀.verts
      _ = Nat.card V - N₀.verts.ncard := by rw [Nat.card_coe_set_eq]
      _ = Nat.card V - 2 * N₀.edgeSet.ncard := by rw [hVerts]
  have hDiffLower :
      Nat.card V - 2 * (Subgraph.coeSubgraph N).edgeSet.ncard ≤
        (C.edgeSet \ (Subgraph.coeSubgraph N).edgeSet).ncard := by
    rw [← hCompl]
    exact hRangeLe
  have hSubset : (Subgraph.coeSubgraph N).edgeSet ⊆ C.edgeSet :=
    Subgraph.edgeSet_mono (Subgraph.coeSubgraph_le N)
  have hSplit :
      (C.edgeSet \ (Subgraph.coeSubgraph N).edgeSet).ncard +
          (Subgraph.coeSubgraph N).edgeSet.ncard =
        C.edgeSet.ncard :=
    Set.ncard_diff_add_ncard_of_subset hSubset
  have hMain :
      Nat.card V - (Subgraph.coeSubgraph N).edgeSet.ncard ≤
        (C.edgeSet \ (Subgraph.coeSubgraph N).edgeSet).ncard +
          (Subgraph.coeSubgraph N).edgeSet.ncard := by
    omega
  rw [hSplit] at hMain
  exact hMain

/-- Helper for Exercise 4.29: minimumity forces the outside edges of `C` to be exactly the range
of any chosen covering-edge family on the vertices unmatched by an internal maximum matching. -/
lemma outside_edge_diff_eq_range_of_minimumity
    {C : G.Subgraph} (hC : C.IsMinimumCardinalityEdgeCover) {N : C.coe.Subgraph}
    (hN : N.IsMaximumCardinalityMatching)
    {f : {v // v ∉ (Subgraph.coeSubgraph N).verts} → G.edgeSet}
    (hf_out : ∀ u, (f u : Sym2 V) ∈ C.edgeSet \ (Subgraph.coeSubgraph N).edgeSet)
    (hf_inc : ∀ u, (u : V) ∈ (f u : Sym2 V)) :
    C.edgeSet \ (Subgraph.coeSubgraph N).edgeSet = Set.range (fun u ↦ (f u : Sym2 V)) := by
  classical
  let N₀ : G.Subgraph := Subgraph.coeSubgraph N
  let D : G.Subgraph :=
    G.toSubgraph
      (SimpleGraph.fromEdgeSet (N₀.edgeSet ∪ Set.range (fun u ↦ (f u : Sym2 V))))
      (chosen_completion_edge_family_fromEdgeSet_le G)
  have hDcover : D.IsEdgeCover := by
    -- The comparison subgraph is the chosen completion of the internal matching `N₀`.
    simpa [D, N₀] using
      (chosen_completion_subgraph_isEdgeCover_of_isMatching
        G hN.isMatching.coeSubgraph hf_inc)
  have hC_le : C.edgeSet.ncard ≤ D.edgeSet.ncard :=
    hC.minimum D hDcover
  have hD_edgeSet :
      D.edgeSet = N₀.edgeSet ∪ Set.range (fun u ↦ (f u : Sym2 V)) := by
    -- This turns the comparison against `D` into a concrete set-cardinality statement.
    change
      (SimpleGraph.fromEdgeSet (N₀.edgeSet ∪ Set.range (fun u ↦ (f u : Sym2 V)))).edgeSet =
        N₀.edgeSet ∪ Set.range (fun u ↦ (f u : Sym2 V))
    rw [SimpleGraph.edgeSet_fromEdgeSet]
    ext e
    constructor
    · intro he
      exact he.1
    · intro he
      refine ⟨he, ?_⟩
      exact G.edgeSet_subset_compl_diagSet
        (chosen_completion_edge_family_subset_edgeSet G he)
  have hD_le : D.edgeSet.ncard ≤ Nat.card V - N₀.edgeSet.ncard := by
    -- Any completion of a matching uses at most one extra edge per unmatched vertex.
    simpa [N₀] using
      (completion_edge_cover_ncard_le_of_isMatching
        G hN.isMatching.coeSubgraph hD_edgeSet)
  have hLower : Nat.card V - N₀.edgeSet.ncard ≤ C.edgeSet.ncard :=
    edge_cover_card_ge_nat_card_sub_internal_maximum_matching
      G hC.isEdgeCover hN
  have hCardEq : C.edgeSet.ncard = Nat.card V - N₀.edgeSet.ncard := by
    apply le_antisymm
    · exact le_trans hC_le hD_le
    · exact hLower
  have hSubset : N₀.edgeSet ⊆ C.edgeSet :=
    Subgraph.edgeSet_mono (Subgraph.coeSubgraph_le N)
  have hDiffCard :
      (C.edgeSet \ N₀.edgeSet).ncard = Nat.card V - 2 * N₀.edgeSet.ncard := by
    -- Splitting `C.edgeSet` into the internal matching edges and the outside edges isolates the
    -- unmatched-vertex contribution.
    have hSplit :
        (C.edgeSet \ N₀.edgeSet).ncard + N₀.edgeSet.ncard = C.edgeSet.ncard :=
      Set.ncard_diff_add_ncard_of_subset hSubset
    rw [hCardEq] at hSplit
    omega
  have hVerts :
      N₀.verts.ncard = 2 * N₀.edgeSet.ncard :=
    ncard_verts_eq_two_mul_ncard_edgeSet_of_isMatching
      G hN.isMatching.coeSubgraph
  have hCompl :
      Nat.card {v // v ∉ N₀.verts} = Nat.card V - 2 * N₀.edgeSet.ncard := by
    have hCompl' : (N₀.vertsᶜ).ncard = Nat.card V - 2 * N₀.edgeSet.ncard := by
      rw [Set.ncard_compl, hVerts]
    simpa [Nat.card_coe_set_eq] using hCompl'
  have hf_inj : Function.Injective f :=
    covering_edge_choice_injective G hN hf_out hf_inc
  have hRangeCard :
      (Set.range fun u : {v // v ∉ N₀.verts} ↦ (f u : Sym2 V)).ncard =
        Nat.card {v // v ∉ N₀.verts} := by
    exact Set.ncard_range_of_injective (Subtype.val_injective.comp hf_inj)
  have hDiffEqRangeCard :
      (C.edgeSet \ N₀.edgeSet).ncard =
        (Set.range fun u : {v // v ∉ N₀.verts} ↦ (f u : Sym2 V)).ncard := by
    rw [hDiffCard, hRangeCard, hCompl]
  have hRangeSubset :
      Set.range (fun u : {v // v ∉ N₀.verts} ↦ (f u : Sym2 V)) ⊆ C.edgeSet \ N₀.edgeSet := by
    rintro e ⟨u, rfl⟩
    exact hf_out u
  have hDiffLe :
      (C.edgeSet \ N₀.edgeSet).ncard ≤
        (Set.range fun u : {v // v ∉ N₀.verts} ↦ (f u : Sym2 V)).ncard := by
    exact le_of_eq hDiffEqRangeCard
  -- The chosen outside edges already sit inside the outside part of `C`, so equal cardinalities
  -- upgrade the inclusion to equality.
  exact (Set.eq_of_subset_of_ncard_le hRangeSubset hDiffLe).symm

/-- Helper for Exercise 4.29: a minimum edge cover decomposes into an internal maximum matching
plus one edge for each unmatched vertex of that matching. -/
lemma exists_completion_from_internal_maximum_matching_of_minimum_edge_cover
    {C : G.Subgraph} (hC : C.IsMinimumCardinalityEdgeCover) {N : C.coe.Subgraph}
    (hN : N.IsMaximumCardinalityMatching) :
    ∃ f : {v // v ∉ (Subgraph.coeSubgraph N).verts} → G.edgeSet,
      (∀ u, (u : V) ∈ (f u : Sym2 V)) ∧
        C.edgeSet = (Subgraph.coeSubgraph N).edgeSet ∪ Set.range fun u ↦ (f u : Sym2 V) := by
  -- Route correction: after the Gallai lower bound is exact in the minimum case, identify
  -- `C.edgeSet \ (Subgraph.coeSubgraph N).edgeSet` with the range of the chosen covering-edge map
  -- by equal finite cardinalities.
  classical
  let N₀ : G.Subgraph := Subgraph.coeSubgraph N
  let f : {v // v ∉ N₀.verts} → G.edgeSet := fun u ↦
    ⟨Classical.choose
        (unmatched_vertex_has_covering_edge_outside_internal_matching
          G hC.isEdgeCover u),
      C.edgeSet_subset
        (Classical.choose_spec
          (unmatched_vertex_has_covering_edge_outside_internal_matching
            G hC.isEdgeCover u)).1.1⟩
  have hf_out : ∀ u, (f u : Sym2 V) ∈ C.edgeSet \ N₀.edgeSet := by
    intro u
    exact (Classical.choose_spec
      (unmatched_vertex_has_covering_edge_outside_internal_matching
        G hC.isEdgeCover u)).1
  have hf_inc : ∀ u, (u : V) ∈ (f u : Sym2 V) := by
    intro u
    exact (Classical.choose_spec
      (unmatched_vertex_has_covering_edge_outside_internal_matching
        G hC.isEdgeCover u)).2
  refine ⟨f, hf_inc, ?_⟩
  have hDiffEq :
      C.edgeSet \ N₀.edgeSet = Set.range (fun u ↦ (f u : Sym2 V)) :=
    outside_edge_diff_eq_range_of_minimumity
      G hC hN hf_out hf_inc
  have hSubset : N₀.edgeSet ⊆ C.edgeSet :=
    Subgraph.edgeSet_mono (Subgraph.coeSubgraph_le N)
  -- Reassemble `C.edgeSet` from its internal matching edges and the outside edges just identified.
  calc
    C.edgeSet = N₀.edgeSet ∪ (C.edgeSet \ N₀.edgeSet) := by
      symm
      exact Set.union_diff_cancel hSubset
    _ = N₀.edgeSet ∪ Set.range (fun u ↦ (f u : Sym2 V)) := by rw [hDiffEq]

/-- Exercise 4.29 (1). An edge cover `C` has minimum cardinality if and only if it arises from a
maximum-cardinality matching `M` by adjoining, for each vertex not covered by `M`, an edge of `G`
incident to that vertex. -/
theorem is_minimum_cardinality_edge_cover_iff_exists_maximum_cardinality_matching
    {C : G.Subgraph} :
    C.IsMinimumCardinalityEdgeCover ↔
      ∃ M : G.Subgraph,
        ∃ f : {v // v ∉ M.verts} → G.edgeSet,
          M.IsMaximumCardinalityMatching ∧
            (∀ u, (u : V) ∈ (f u : Sym2 V)) ∧
            C.edgeSet = M.edgeSet ∪ Set.range fun u ↦ (f u : Sym2 V) := by
  classical
  constructor
  · intro hC
    obtain ⟨N, hNmax⟩ : ∃ N : C.coe.Subgraph, N.IsMaximumCardinalityMatching :=
      Subgraph.exists_isMaximumCardinalityMatching
    -- Route correction: the proof works through an internal maximum matching of `C`, then upgrades
    -- it to a global maximum by comparing minimum edge-cover cardinalities with matching
    -- completions.
    obtain ⟨f, hincident, hdecomp⟩ :
        ∃ f : {v // v ∉ (Subgraph.coeSubgraph N).verts} → G.edgeSet,
          (∀ u, (u : V) ∈ (f u : Sym2 V)) ∧
            C.edgeSet = (Subgraph.coeSubgraph N).edgeSet ∪ Set.range fun u ↦ (f u : Sym2 V) :=
      exists_completion_from_internal_maximum_matching_of_minimum_edge_cover
        G hC hNmax
    refine ⟨Subgraph.coeSubgraph N, f, ?_, hincident, hdecomp⟩
    refine ⟨hNmax.isMatching.coeSubgraph, ?_⟩
    intro M hM
    let hNoIsolated : ∀ v : V, ∃ w : V, G.Adj v w := fun v ↦
      hC.isEdgeCover.exists_adj v
    let D : G.Subgraph :=
      G.toSubgraph
        (SimpleGraph.fromEdgeSet
          (M.edgeSet ∪ Set.range
            (fun u : {v // v ∉ M.verts} ↦
              ((completionEdge G M hNoIsolated u : G.edgeSet) : Sym2 V))))
        (completion_edge_family_fromEdgeSet_le G hNoIsolated)
    -- Compare the given minimum edge cover `C` with the canonical completion of the arbitrary
    -- matching `M`.
    have hDcover : D.IsEdgeCover := by
      simpa [D] using
        completion_subgraph_isEdgeCover_of_isMatching G hM hNoIsolated
    have hC_le : C.edgeSet.ncard ≤ D.edgeSet.ncard :=
      hC.minimum D hDcover
    have hD_le : D.edgeSet.ncard ≤ Nat.card V - M.edgeSet.ncard := by
      simpa [D] using
        completion_edge_cover_ncard_le_of_isMatching
          G hM (completion_subgraph_edgeSet_eq G hNoIsolated)
    -- The internal maximum matching inside `C` already attains the global maximum size by the
    -- Gallai lower bound.
    have hLower :
        Nat.card V - (Subgraph.coeSubgraph N).edgeSet.ncard ≤ C.edgeSet.ncard :=
      edge_cover_card_ge_nat_card_sub_internal_maximum_matching
        G hC.isEdgeCover hNmax
    have hCompare :
        Nat.card V - (Subgraph.coeSubgraph N).edgeSet.ncard ≤ Nat.card V - M.edgeSet.ncard :=
      le_trans hLower (le_trans hC_le hD_le)
    have hNVertsLe : 2 * (Subgraph.coeSubgraph N).edgeSet.ncard ≤ Nat.card V := by
      have hVerts :
          (Subgraph.coeSubgraph N).verts.ncard =
            2 * (Subgraph.coeSubgraph N).edgeSet.ncard :=
        ncard_verts_eq_two_mul_ncard_edgeSet_of_isMatching
          G hNmax.isMatching.coeSubgraph
      have hVertsLe : (Subgraph.coeSubgraph N).verts.ncard ≤ Nat.card V := by
        simpa using Set.ncard_le_ncard (Subgraph.coeSubgraph N).verts.subset_univ
      rw [hVerts] at hVertsLe
      exact hVertsLe
    have hMVertsLe : 2 * M.edgeSet.ncard ≤ Nat.card V := by
      have hVerts : M.verts.ncard = 2 * M.edgeSet.ncard :=
        ncard_verts_eq_two_mul_ncard_edgeSet_of_isMatching G hM
      have hVertsLe : M.verts.ncard ≤ Nat.card V := by
        simpa using Set.ncard_le_ncard M.verts.subset_univ
      rw [hVerts] at hVertsLe
      exact hVertsLe
    omega
  · rintro ⟨M, f, hMmax, hincident, hC⟩
    refine ⟨hMmax.isMatching.isEdgeCover_of_completion hincident hC, ?_⟩
    intro C' hC'
    obtain ⟨N, hNmaxInC'⟩ : ∃ N : C'.coe.Subgraph, N.IsMaximumCardinalityMatching :=
      Subgraph.exists_isMaximumCardinalityMatching
    -- Compare the proposed completion of `M` against an arbitrary edge cover `C'`.
    have hUpper :
        C.edgeSet.ncard ≤ Nat.card V - M.edgeSet.ncard :=
      completion_edge_cover_ncard_le_of_isMatching
        G hMmax.isMatching hC
    have hLower :
        Nat.card V - (Subgraph.coeSubgraph N).edgeSet.ncard ≤ C'.edgeSet.ncard :=
      edge_cover_card_ge_nat_card_sub_internal_maximum_matching
        G hC' hNmaxInC'
    -- The global maximum property of `M` dominates the internal maximum matching extracted from
    -- `C'`, so the Gallai lower bound for `C'` is at least the completion size of `M`.
    have hN_le_M :
        (Subgraph.coeSubgraph N).edgeSet.ncard ≤ M.edgeSet.ncard :=
      hMmax.maximum (Subgraph.coeSubgraph N) hNmaxInC'.isMatching.coeSubgraph
    have hBridge :
        Nat.card V - M.edgeSet.ncard ≤
          Nat.card V - (Subgraph.coeSubgraph N).edgeSet.ncard := by
      omega
    exact le_trans hUpper (le_trans hBridge hLower)

end MinimumEdgeCover

section PolytopeTheorem

variable (G : SimpleGraph V) [Fintype V]

/- For the reverse inclusion, keep joint weights y and total vertex loads d.
Uncrossing lets us decrease an excessive load at minimum total load, so d = 1.
The odd inequalities then place y in the matching polytope. Cost separation
turns completions of its matchings into the required inclusion. -/
namespace Cover429
local instance coverDecEq : DecidableEq V := Classical.decEq V
local instance coverDecRel : DecidableRel G.Adj := Classical.decRel G.Adj
open scoped Classical

/-- A joint edge has weight y. The excess d v − deg y v pays for an
individual edge at v, which can be chosen independently of the matching. -/
private def inc (v : V) := Finset.univ.filter fun e : G.edgeSet => e.1 ∈ G.incidenceFinset v
private def deg (y : G.edgeSet → ℝ) (v : V) := (inc G v).sum y
private def score (y : G.edgeSet → ℝ) (d : V → ℝ) (S : Set V) :=
  2 * S.toFinset.sum d - 2 * (E[G] S).sum y - S.ncard

private lemma balance (y : G.edgeSet → ℝ) (d : V → ℝ) (S : Set V) :
    score G y d S =
      (δ[G] S).sum y + ∑ v ∈ S.toFinset, (2*d v - 1 - deg G y v) := by
  have h : S.toFinset.sum (deg G y) = 2 * (E[G] S).sum y + (δ[G] S).sum y :=
    sumIncidenceOn_eq_twice_inducedEdgeSum_addCutSum G S y
  simp only [score,Finset.sum_sub_distrib,← Finset.mul_sum,Finset.sum_const,nsmul_eq_mul,
    mul_one,h,Set.ncard_eq_toFinset_card']
  ring

private lemma cut_uncross (y : G.edgeSet → ℝ) (hy : 0 ≤ y) (S T : Set V) :
    (δ[G] (S ∩ T)).sum y + (δ[G] (S ∪ T)).sum y ≤ (δ[G] S).sum y + (δ[G] T).sum y ∧
    (δ[G] (S \ T)).sum y + (δ[G] (T \ S)).sum y ≤ (δ[G] S).sum y + (δ[G] T).sum y := by
  have h (U : Set V) : (δ[G] U).sum y =
      ∑ e, if e ∈ δ[G] U then y e else 0 := by rw [← Finset.sum_filter]; simp
  simp only [h,← Finset.sum_add_distrib]
  have aux (e : G.edgeSet) :
      (if e ∈ δ[G] (S ∩ T) then y e else 0) + (if e ∈ δ[G] (S ∪ T) then y e else 0) ≤
        (if e ∈ δ[G] S then y e else 0) + (if e ∈ δ[G] T then y e else 0) ∧
      (if e ∈ δ[G] (S \ T) then y e else 0) + (if e ∈ δ[G] (T \ S) then y e else 0) ≤
        (if e ∈ δ[G] S then y e else 0) + (if e ∈ δ[G] T then y e else 0) := by
    by_cases a : e.1.out.1 ∈ S <;> by_cases b : e.1.out.2 ∈ S <;>
      by_cases c : e.1.out.1 ∈ T <;> by_cases d : e.1.out.2 ∈ T <;>
      simp [mem_cutEdgeFinset_edge_iff,a,b,c,d] <;> exact (show 0 ≤ y e from hy e)
  exact ⟨Finset.sum_le_sum fun e _ => (aux e).1,Finset.sum_le_sum fun e _ => (aux e).2⟩

private def tight (y : G.edgeSet → ℝ) (d : V → ℝ) (v : V) :=
  { S : Set V | v ∈ S ∧ Odd S.ncard ∧ score G y d S = 1 }

private lemma tight_inter (y : G.edgeSet → ℝ) (d : V → ℝ)
    (hy : 0 ≤ y) (hd : 1 ≤ d) (hle : deg G y ≤ d)
    (ho : ∀ S : Set V, Odd S.ncard → 1 ≤ score G y d S)
    (v : V) (hv : 1 < d v) {S T : Set V}
    (hS : S ∈ tight G y d v) (hT : T ∈ tight G y d v) :
    S ∩ T ∈ tight G y d v := by
  obtain ⟨hs,hsodd,hs1⟩ := hS
  obtain ⟨ht,htodd,ht1⟩ := hT
  have hc := cut_uncross G y hy S T
  let w := fun a => 2*d a - 1 - deg G y a
  have hpos : 0 < (S ∩ T).toFinset.sum w := by
    apply Finset.sum_pos'
    · intro a _
      have ha : 1 ≤ d a := hd a
      linarith [hle a]
    · exact ⟨v,Set.mem_toFinset.mpr ⟨hs,ht⟩,by linarith [hle v]⟩
  have hsum (A B : Set V) :
      (A \ B).toFinset.sum w + (A ∩ B).toFinset.sum w = A.toFinset.sum w := by
    rw [Set.toFinset_diff, Set.toFinset_inter,
      show A.toFinset \ B.toFinset = A.toFinset \ (A.toFinset ∩ B.toFinset) by ext; simp]
    exact Finset.sum_sdiff Finset.inter_subset_left
  have hi : Odd (S ∩ T).ncard := by
    by_contra hn
    have hdiff (A B : Set V) (ha : Odd A.ncard) (hab : ¬ Odd (A ∩ B).ncard) :
        Odd (A \ B).ncard := by
      have h := Set.ncard_diff_add_ncard_of_subset (show A ∩ B ⊆ A from Set.inter_subset_left)
      rw [show A \ (A ∩ B) = A \ B by ext; simp] at h
      simp only [Nat.odd_iff] at ha hab ⊢
      omega
    have hs' := ho _ (hdiff S T hsodd hn)
    have ht' := ho _ (hdiff T S htodd (by rwa [Set.inter_comm]))
    have hst := hsum S T
    have hts := hsum T S
    rw [Set.toFinset_inter,Finset.inter_comm,← Set.toFinset_inter] at hts
    simp only [balance] at hs1 ht1 hs' ht'
    unfold w at hst hts hpos
    simp only [Set.toFinset_diff,Set.toFinset_inter] at hst hts hpos hs' ht'
    linarith only [hst,hts,hpos,hs',ht',hs1,ht1,hc.2]
  have hu : Odd (S ∪ T).ncard := by
    have h := Set.ncard_union_add_ncard_inter S T
    simp only [Nat.odd_iff] at hsodd htodd hi ⊢
    omega
  refine ⟨⟨hs,ht⟩,hi,le_antisymm ?_ (ho _ hi)⟩
  have h := ho _ hu
  have ha : (S ∪ T).toFinset.sum w + (S ∩ T).toFinset.sum w =
      S.toFinset.sum w + T.toFinset.sum w := by
    rw [Set.toFinset_union,Set.toFinset_inter,Finset.sum_union_inter]
  simp only [balance] at hs1 ht1 h ⊢
  unfold w at ha
  simp only [Set.toFinset_union,Set.toFinset_inter] at ha h ⊢
  linarith only [ha,h,hs1,ht1,hc.1]

private lemma mem_inc (e : G.edgeSet) (v : V) : e ∈ inc G v ↔ v ∈ e.1 := by
  simp [inc,SimpleGraph.mem_incidenceFinset,SimpleGraph.edge_mem_incidenceSet_iff]

private lemma edge_inside (e : G.edgeSet) (S : Set V) :
    e ∈ E[G] S ↔ ∀ a ∈ e.1, a ∈ S := by
  have hout : s(e.1.out.1,e.1.out.2) = e.1 := e.1.out_eq
  have h : G.Adj e.1.out.1 e.1.out.2 := G.mem_edgeSet.mp (by rw [hout]; exact e.prop)
  rw [mem_inducedEdgeFinset_iff,← hout,SimpleGraph.Subgraph.mem_edgeSet]
  simp only [Sym2.mem_iff]
  simp [SimpleGraph.Subgraph.induce,h,or_imp,forall_and]

/-- At a vertex of excess degree all tight odd sets have a least member.
An internal positive edge there can be split without violating any tight set. -/
private lemma choose_edge (y : G.edgeSet → ℝ) (d : V → ℝ)
    (hy : 0 ≤ y) (hd : 1 ≤ d) (hle : deg G y ≤ d)
    (ho : ∀ S : Set V, Odd S.ncard → 1 ≤ score G y d S)
    (v : V) (hv : 1 < d v) (hi : (inc G v).Nonempty) :
    ∃ e ∈ inc G v, (y e = 0 → deg G y v = 0) ∧
      ∀ S ∈ tight G y d v, 0 < y e ∧ e ∈ E[G] S := by
  by_cases hn : (tight G y d v).Nonempty
  · obtain ⟨S,hs,hmin⟩ := Set.Finite.exists_minimalFor id _ (Set.toFinite _) hn
    obtain ⟨e,he,hpos,hin⟩ : ∃ e ∈ inc G v, 0 < y e ∧ e ∈ E[G] S := by
      by_contra! h
      have hcut : deg G y v ≤ (δ[G] S).sum y := by
        calc
          _ = ∑ e ∈ inc G v, if e ∈ δ[G] S then y e else 0 := by
            refine Finset.sum_congr rfl fun e he => ?_
            have hye : 0 ≤ y e := hy e
            by_cases hp : 0 < y e
            · have hout := h e he hp
              have hm := (mem_inc G e v).mp he
              have ho' : Sym2.Mem.other hm ∉ S := by
                intro h'
                apply hout
                rw [edge_inside,← Sym2.other_spec hm]
                simp only [Sym2.mem_iff]
                rintro a (rfl|rfl)
                · exact hs.1
                · exact h'
              rw [if_pos ((mem_cutEdgeFinset_iff G).mpr ⟨v,hs.1,_,ho',Sym2.other_spec hm⟩)]
            · simp [le_antisymm (le_of_not_gt hp) hye]
          _ ≤ _ := by
            rw [← Finset.sum_filter]
            exact Finset.sum_le_sum_of_subset_of_nonneg
              (fun _ he => (Finset.mem_filter.mp he).2) (fun i _ _ => hy i)
      have hw : 2*d v - 1 - deg G y v ≤ ∑ a ∈ S.toFinset, (2*d a - 1 - deg G y a) := by
        refine Finset.single_le_sum (f := fun a => 2*d a - 1 - deg G y a) ?_
          (Set.mem_toFinset.mpr hs.1)
        intro a _
        linarith [show 1 ≤ d a from hd a,hle a]
      linarith [balance G y d S,hs.2.2]
    refine ⟨e,he,fun h => (hpos.ne' h).elim,?_⟩
    intro T ht
    have hsub : S ⊆ S ∩ T :=
      hmin (tight_inter G y d hy hd hle ho v hv hs ht) Set.inter_subset_left
    exact ⟨hpos,(edge_inside G e T).mpr fun a ha =>
      (hsub ((edge_inside G e S).mp hin a ha)).2⟩
  · by_cases h : deg G y v = 0
    · obtain ⟨e,he⟩ := hi
      exact ⟨e,he,fun _ => h,fun S hs => (hn ⟨S,hs⟩).elim⟩
    obtain ⟨e,he,hp⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    exact ⟨e,he,fun h => (hp h).elim,fun S hs => (hn ⟨S,hs⟩).elim⟩

private def cost (p : G.edgeSet → ℝ) (b : V → ℝ) (y : G.edgeSet → ℝ) (d : V → ℝ) :=
  (∑ e, p e * y e) + ∑ v, b v * (d v - deg G y v)

private def lower {ι : Type u} [DecidableEq ι] (x : ι → ℝ) (a : ι) (t : ℝ) :=
  fun i => x i - if i = a then t else 0

private lemma sum_lower {ι : Type u} [DecidableEq ι] (x : ι → ℝ) (a : ι)
    (t : ℝ) (U : Finset ι) :
    U.sum (lower x a t) = U.sum x - if a ∈ U then t else 0 := by
  simp [lower,Finset.sum_sub_distrib]

private lemma step_cost (p : G.edgeSet → ℝ) (b : V → ℝ) (hb : 0 ≤ b)
    (hp : ∀ v e, e ∈ inc G v → b v ≤ p e)
    (y : G.edgeSet → ℝ) (d : V → ℝ) (v : V) (e : G.edgeSet) (he : e ∈ inc G v)
    {t a : ℝ} (ha : 0 ≤ a) (ht : a ≤ t) :
    cost G p b (lower y e a) (lower d v t) ≤ cost G p b y d := by
  have hm := (mem_inc G e v).mp he
  let w := Sym2.Mem.other hm
  have hw : s(v,w) = e.1 := Sym2.other_spec hm
  have hne : v ≠ w := G.ne_of_adj (G.mem_edgeSet.mp (by rw [hw]; exact e.prop))
  have hw' : e ∈ inc G w := by rw [mem_inc,← hw,Sym2.mem_iff]; simp
  have heq : ∑ f, p f * lower y e a f = (∑ f, p f * y f) - p e * a := by
    simp [lower,mul_sub,mul_ite,Finset.sum_sub_distrib]
  have hv (u : V) :
      b u * (lower d v t u - deg G (lower y e a) u) =
        b u * (d u - deg G y u) - (if u = v then b v * (t-a) else 0) +
          (if u = w then b w * a else 0) := by
    simp only [lower,deg]
    rw [show (∑ f ∈ inc G u, (y f - if f = e then a else 0)) =
        (inc G u).sum y - if e ∈ inc G u then a else 0 from sum_lower y e a _]
    simp only [mem_inc,← hw,Sym2.mem_iff]
    by_cases huv : u = v
    · subst u; simp [hne]; ring
    by_cases huw : u = w
    · subst u; simp [huv]; ring
    simp [huv,huw]
  unfold cost
  rw [heq]
  simp only [hv,Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_ite_eq',
    Finset.mem_univ,if_true]
  linarith [mul_le_mul_of_nonneg_right (hp w e hw') ha,
    mul_nonneg (show 0 ≤ b v from hb v) (sub_nonneg.mpr ht)]

private lemma step_down (y : G.edgeSet → ℝ) (d : V → ℝ)
    (hy : 0 ≤ y) (hd : 1 ≤ d) (hle : deg G y ≤ d)
    (ho : ∀ S : Set V, Odd S.ncard → 1 ≤ score G y d S)
    (v : V) (hv : 1 < d v) (hi : (inc G v).Nonempty) :
    ∃ e ∈ inc G v, ∃ t a : ℝ, 0 < t ∧ 0 ≤ a ∧ a ≤ t ∧
      0 ≤ lower y e a ∧ lower y e a ≤ y ∧ 1 ≤ lower d v t ∧ lower d v t ≤ d ∧
      deg G (lower y e a) ≤ lower d v t ∧
      ∀ S : Set V, Odd S.ncard → 1 ≤ score G (lower y e a) (lower d v t) S := by
  obtain ⟨e,he,he0,heT⟩ := choose_edge G y d hy hd hle ho v hv hi
  let slack (S : Set V) := if 1 < score G y d S then (score G y d S - 1)/2 else 1
  have hsl (S) : 0 < slack S := by unfold slack; split <;> linarith
  obtain ⟨S₀,_,hmin⟩ := Finset.exists_min_image Finset.univ slack ⟨∅,Finset.mem_univ _⟩
  let t := min (slack S₀) (min (d v - 1) (if 0 < y e then y e else 1))
  let a := if 0 < y e then t else 0
  have ht : 0 < t := lt_min (hsl _) (lt_min (by linarith) (by split <;> linarith))
  have ht' := (min_le_right (slack S₀) (min (d v - 1) (if 0 < y e then y e else 1)))
  change t ≤ _ at ht'
  obtain ⟨htd,hte⟩ := le_min_iff.mp ht'
  have ha : 0 ≤ a := by unfold a; split <;> linarith
  have hat : a ≤ t := by unfold a; split <;> linarith
  have hae : a ≤ y e := by
    by_cases hp : 0 < y e
    · simpa [a,hp] using hte
    · simpa [a,hp] using (show 0 ≤ y e from hy e)
  have hd' : 1 ≤ lower d v t := by
    intro w
    change 1 ≤ d w - _
    by_cases hw : w = v
    · subst w; simp; linarith
    simpa [hw] using (show 1 ≤ d w from hd w)
  refine ⟨e,he,t,a,ht,ha,hat,?_,?_,hd',?_,?_,?_⟩
  · intro f
    by_cases hf : f = e
    · subst f; simpa [lower] using hae
    simpa [lower,hf] using (show 0 ≤ y f from hy f)
  · intro f; simp [lower]; split <;> linarith
  · intro w; simp [lower]; split <;> linarith
  · intro w
    change (inc G w).sum (lower y e a) ≤ _
    rw [sum_lower]
    change deg G y w - _ ≤ _
    by_cases hw : w = v
    · subst w
      rw [if_pos he]
      by_cases hp : 0 < y e
      · simpa [lower,a,hp] using hle v
      rw [he0 (le_antisymm (le_of_not_gt hp) (hy e))]
      have h : 1 ≤ lower d v t v := hd' v
      linarith
    simp [lower,hw]
    split <;> linarith [hle w]
  · intro S hS
    have h := ho S hS
    have heq : score G (lower y e a) (lower d v t) S =
        score G y d S - 2 * (if v ∈ S then t else 0) +
          2 * (if e ∈ E[G] S then a else 0) := by
      rw [score,sum_lower,sum_lower,score]
      simp only [Set.mem_toFinset]
      ring
    rw [heq]
    by_cases hvs : v ∈ S
    · rw [if_pos hvs]
      rcases h.eq_or_lt with hs | hs
      · obtain ⟨hp,hin⟩ := heT S ⟨hvs,hS,hs.symm⟩
        rw [if_pos hin,show a = t from if_pos hp]
        linarith
      · have hu : t ≤ slack S := le_trans (min_le_left ..) (hmin S (Finset.mem_univ _))
        rw [show slack S = _ from if_pos hs] at hu
        split <;> linarith
    rw [if_neg hvs]
    split <;> linarith

private lemma matching_bound (p : G.edgeSet → ℝ) (b : V → ℝ) (hb : 0 ≤ b)
    (hp : ∀ v e, e ∈ inc G v → b v ≤ p e)
    (x : G.edgeSet → ℝ) (hx : x ∈ edge_cover_perfect_formulation G) :
    ∃ y ∈ G.matchingPolytope, cost G p b y 1 ≤ ∑ e, p e * x e := by
  have hdeg : 1 ≤ deg G x := hx.2.1
  let K : Set ((G.edgeSet → ℝ) × (V → ℝ)) :=
    Set.Icc (0,1) (x,deg G x) ∩ {z | deg G z.1 ≤ z.2 ∧
      cost G p b z.1 z.2 ≤ ∑ e, p e * x e ∧
      ∀ S : Set V, Odd S.ncard → 1 ≤ score G z.1 z.2 S}
  have hcomp : IsCompact K := by
    apply isCompact_Icc.inter_right
    simp only [Set.setOf_and,Set.setOf_forall]
    refine IsClosed.inter (isClosed_le ?_ continuous_snd) (IsClosed.inter
      (isClosed_le ?_ continuous_const) (isClosed_iInter fun S => isClosed_iInter fun _ =>
        isClosed_le continuous_const ?_))
    · unfold deg; fun_prop
    · unfold cost deg; fun_prop
    · unfold score; fun_prop
  have hne : (x,deg G x) ∈ K := by
    refine ⟨⟨⟨fun e => (hx.1 e).1,hdeg⟩,le_rfl⟩,le_rfl,by simp [cost],?_⟩
    intro S hS
    have h : S.toFinset.sum (deg G x) = 2 * (E[G] S).sum x + (δ[G] S).sum x :=
      sumIncidenceOn_eq_twice_inducedEdgeSum_addCutSum G S x
    change 1 ≤ score G x (deg G x) S
    unfold score
    linarith [hx.2.2 S hS]
  obtain ⟨⟨y,d⟩,⟨⟨⟨hy,hd⟩,⟨hyx,hdu⟩⟩,hle,hc,ho⟩,hmin⟩ :=
    hcomp.exists_isMinOn (f := fun z => ∑ v, z.2 v) ⟨_,hne⟩ (by fun_prop)
  change 1 ≤ d at hd
  change deg G y ≤ d at hle
  change ∀ S : Set V, Odd S.ncard → 1 ≤ score G y d S at ho
  have heq : d = 1 := by
    refine le_antisymm ?_ hd
    intro v
    change d v ≤ 1
    by_contra! hv
    have hi : (inc G v).Nonempty := by
      obtain ⟨e,he,_⟩ := Finset.exists_ne_zero_of_sum_ne_zero
        (show (inc G v).sum x ≠ 0 from ne_of_gt (lt_of_lt_of_le zero_lt_one (hdeg v)))
      exact ⟨e,he⟩
    obtain ⟨e,he,t,a,ht,ha,hat,hy',hy'',hd',hd'',hl',ho'⟩ :=
      step_down G y d hy hd hle ho v hv hi
    have hm : (lower y e a,lower d v t) ∈ K :=
      ⟨⟨⟨hy',hd'⟩,hy''.trans hyx,hd''.trans hdu⟩,hl',
        (step_cost G p b hb hp y d v e he ha hat).trans hc,ho'⟩
    have hn : (∑ w, d w) ≤ ∑ w, lower d v t w := hmin hm
    rw [sum_lower,if_pos (Finset.mem_univ _)] at hn
    linarith
  subst d
  refine ⟨y,?_,hc⟩
  rw [matchingPolytope_eq_matchingConstraintSet]
  refine ⟨hy,hle,?_⟩
  intro S hS
  have h := ho S hS
  simp only [score, Pi.one_apply, Finset.sum_const,nsmul_eq_mul,mul_one,
    Set.ncard_eq_toFinset_card'] at h
  rw [Set.ncard_eq_toFinset_card']
  linarith

/-- Complete a matching with a cheapest edge at every uncovered vertex, and
include all negative-cost edges. Repeated choices of the same edge only help. -/
private lemma complete_cost (c : G.edgeSet → ℝ) (f : V → G.edgeSet)
    (hf : ∀ v, f v ∈ inc G v) (M : G.Subgraph) (hM : M.IsMatching) :
    ∃ C : G.Subgraph, C.IsEdgeCover ∧
      (∑ e, c e * G.subgraphIncidenceVector ℝ C e) ≤
        (∑ e, min (c e) 0) + cost G (fun e => max (c e) 0)
          (fun v => max (c (f v)) 0) (G.subgraphIncidenceVector ℝ M) 1 := by
  let F := {e : G.edgeSet | c e < 0 ∨ e.1 ∈ M.edgeSet ∨ ∃ v ∉ M.verts, f v = e}
  let C := SimpleGraph.edgeFamilySubgraph G F
  have hC (e : G.edgeSet) : e.1 ∈ C.edgeSet ↔ e ∈ F := by
    rw [show C = SimpleGraph.edgeFamilySubgraph G F from rfl,SimpleGraph.edgeFamilySubgraph_edgeSet]
    exact ⟨fun ⟨a,ha,h⟩ => Subtype.ext h ▸ ha,fun he => ⟨e,he,rfl⟩⟩
  refine ⟨C,?_,?_⟩
  · apply Set.eq_univ_of_forall
    intro v
    rw [Subgraph.mem_support]
    obtain ⟨e,he,hv⟩ : ∃ e ∈ F, v ∈ e.1 := by
      by_cases h : v ∈ M.verts
      · obtain ⟨w,hw,_⟩ := hM h
        exact ⟨⟨s(v,w),M.adj_sub hw⟩,Or.inr (Or.inl (Subgraph.mem_edgeSet.mpr hw)),by simp⟩
      exact ⟨f v,Or.inr (Or.inr ⟨v,h,rfl⟩),(mem_inc G _ _).mp (hf v)⟩
    refine ⟨Sym2.Mem.other hv,Subgraph.mem_edgeSet.mp ?_⟩
    rw [Sym2.other_spec hv]
    exact (hC e).mpr he
  let z := G.subgraphIncidenceVector ℝ M
  let p := fun e => max (c e) 0
  let b := fun v => p (f v) * (1 - deg G z v)
  have hb (v : V) : 0 ≤ b v :=
    mul_nonneg (le_max_right ..) (sub_nonneg.mpr (matchingIncidenceSum_le_one G hM v))
  have hcharge (e : G.edgeSet) :
      c e * G.subgraphIncidenceVector ℝ C e ≤ min (c e) 0 +
        (p e * z e + ∑ v, if f v = e then b v else 0) := by
    have hnon (v : V) (_ : v ∈ Finset.univ) : 0 ≤ if f v = e then b v else 0 :=
      by split; exact hb v; exact le_rfl
    have hsum := Finset.sum_nonneg hnon
    have hz := mul_nonneg (show 0 ≤ p e from le_max_right ..)
      (show 0 ≤ z e from exercise428_subgraphIncidenceVector_nonneg G M e)
    by_cases hn : c e < 0
    · have h := (hC e).mpr (Or.inl hn)
      simp only [subgraphIncidenceVector,h,if_true,mul_one,min_eq_left hn.le]
      linarith
    have hp : p e = c e := max_eq_left (le_of_not_gt hn)
    rw [min_eq_right (le_of_not_gt hn),zero_add]
    by_cases he : e.1 ∈ C.edgeSet
    · simp only [subgraphIncidenceVector,he,if_true,mul_one]
      rcases (hC e).mp he with h|h|⟨v,hv,hf'⟩
      · exact (hn h).elim
      · have hz1 : z e = 1 := by simp [z,subgraphIncidenceVector,h]
        rw [hz1,hp,mul_one]
        exact le_add_of_nonneg_right hsum
      · have h := Finset.single_le_sum (f := fun w => if f w = e then b w else 0)
          hnon (Finset.mem_univ v)
        have hv0 : deg G z v = 0 := subgraphIncidenceSum_eq_zero_of_notMem_verts G hv
        have hb' : b v = c e := by simp [b,hv0,hf',hp]
        simp only [if_pos hf',hb'] at h
        exact le_add_of_nonneg_of_le hz h
    · simp only [subgraphIncidenceVector,he,if_false,mul_zero]
      exact add_nonneg hz hsum
  have h := Finset.sum_le_sum (s := Finset.univ) (fun e _ => hcharge e)
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_comm (f :=
    fun e v => if f v = e then b v else 0)] at h
  simpa only [Finset.sum_ite_eq,Finset.mem_univ,if_true] using h

private lemma cost_convex (p : G.edgeSet → ℝ) (b : V → ℝ) (u k : ℝ) :
    Convex ℝ {y | u ≤ k + cost G p b y 1} := by
  intro x hx y hy a t ha ht hat
  change u ≤ k + cost G p b x 1 at hx
  change u ≤ k + cost G p b y 1 at hy
  have hc : cost G p b (a • x + t • y) 1 =
      a * cost G p b x 1 + t * cost G p b y 1 := by
    unfold cost
    rw [mul_add a,mul_add t,add_add_add_comm]
    congr 1
    · simp only [Finset.mul_sum,← Finset.sum_add_distrib,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
      exact Finset.sum_congr rfl fun i _ => by ring
    · simp only [Finset.mul_sum,← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [deg,Pi.one_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
        Finset.sum_add_distrib,← Finset.mul_sum]
      linear_combination -b i * hat
  change u ≤ k + cost G p b (a • x + t • y) 1
  rw [hc]
  nlinarith [mul_le_mul_of_nonneg_left hx ha,mul_le_mul_of_nonneg_left hy ht,
    congrArg (fun s => s * (u-k)) hat]

private lemma reverse_cover (x : G.edgeSet → ℝ) (hx : x ∈ edge_cover_perfect_formulation G) :
    x ∈ edge_cover_polytope G := by
  classical
  by_contra hn
  have hfin : Set.Finite {z | ∃ C : G.Subgraph, C.IsEdgeCover ∧
      z = G.subgraphIncidenceVector ℝ C} := by
    apply (Set.finite_range (fun F : Set G.edgeSet => fun e => if e ∈ F then (1:ℝ) else 0)).subset
    rintro z ⟨C,_,rfl⟩
    exact ⟨{e | e.1 ∈ C.edgeSet},by ext e; simp [subgraphIncidenceVector]⟩
  obtain ⟨l,u,hx',hl⟩ := geometric_hahn_banach_point_closed (convex_convexHull ℝ _)
    (hfin.isClosed_convexHull ℝ) hn
  let c := fun e : G.edgeSet => l (Pi.single e 1)
  have hc (z : G.edgeSet → ℝ) : l z = ∑ e, c e * z e := by
    have h : z = ∑ e, z e • Pi.single e (1:ℝ) := by ext; simp [Pi.single_apply]
    calc
      l z = l (∑ e, z e • Pi.single e (1:ℝ)) := congrArg l h
      _ = _ := by simp [c,map_sum,mul_comm]
  let p := fun e => max (c e) 0
  have hi (v : V) : (inc G v).Nonempty := by
    have h : 1 ≤ (inc G v).sum x := hx.2.1 v
    obtain ⟨e,he,_⟩ := Finset.exists_ne_zero_of_sum_ne_zero (ne_of_gt (lt_of_lt_of_le zero_lt_one h))
    exact ⟨e,he⟩
  choose f hf hmin using fun v => Finset.exists_min_image _ p (hi v)
  let b := fun v => p (f v)
  obtain ⟨y,hy,hy'⟩ := matching_bound G p b (fun _ => le_max_right ..) hmin x hx
  let k := ∑ e, min (c e) 0
  have hu : u ≤ k + cost G p b y 1 := by
    refine convexHull_min ?_ (cost_convex G p b u k) hy
    rintro _ ⟨M,hM,rfl⟩
    obtain ⟨C,hC,hcost⟩ := complete_cost G c f hf M hM
    have h := hl _ (subset_convexHull ℝ _ ⟨C,hC,rfl⟩)
    rw [hc] at h
    exact h.le.trans hcost
  have hsum : k + (∑ e, p e * x e) ≤ l x := by
    rw [hc]
    unfold k
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro e _
    by_cases h : 0 ≤ c e
    · simp [p,min_eq_right h,max_eq_left h]
    · have h' := le_of_not_ge h
      simp only [p,min_eq_left h',max_eq_right h',zero_mul,add_zero]
      nlinarith [(hx.1 e).2]
  exact hx'.not_ge (hu.trans ((add_le_add_right hy' k).trans hsum))

private lemma cover_valid (C : G.Subgraph) (hC : C.IsEdgeCover) :
    G.subgraphIncidenceVector ℝ C ∈ edge_cover_perfect_formulation G := by
  let z := G.subgraphIncidenceVector ℝ C
  have hv (v : V) : 1 ≤ deg G z v := by
    obtain ⟨w,hw⟩ := (Subgraph.mem_support C).mp (show v ∈ C.support by rw [hC]; simp)
    let e : G.edgeSet := ⟨s(v,w),C.adj_sub hw⟩
    have he : e ∈ inc G v := (mem_inc G e v).mpr (by simp [e])
    have hz : z e = 1 := by simp [z,subgraphIncidenceVector,e,hw]
    exact hz.ge.trans (Finset.single_le_sum (f := z) (fun i _ => exercise428_subgraphIncidenceVector_nonneg G C i) he)
  refine ⟨?_,hv,?_⟩
  · intro e
    simp only [subgraphIncidenceVector]
    split <;> norm_num
  intro S hS
  have hsum : (S.ncard : ℝ) ≤ S.toFinset.sum (deg G z) := by
    simpa [Set.ncard_eq_toFinset_card'] using
      (Finset.sum_le_sum (s := S.toFinset) (f := fun _ => (1:ℝ)) fun v _ => hv v)
  have hbal : S.toFinset.sum (deg G z) = 2 * (E[G] S).sum z + (δ[G] S).sum z :=
    sumIncidenceOn_eq_twice_inducedEdgeSum_addCutSum G S z
  have hnat (s : Finset G.edgeSet) : ∃ a : ℕ, s.sum z = (a : ℝ) := by
    refine ⟨(s.filter fun e => e.1 ∈ C.edgeSet).card,?_⟩
    simp [z,subgraphIncidenceVector,Finset.sum_boole]
  obtain ⟨a,ha⟩ := hnat (E[G] S)
  obtain ⟨b,hb⟩ := hnat (δ[G] S)
  rw [hbal,ha,hb] at hsum
  have h : S.ncard ≤ 2*a+b := by exact_mod_cast hsum
  obtain ⟨k,hk⟩ := hS
  have hl : S.ncard+1 ≤ 2*(a+b) := by omega
  change ((S.ncard : ℝ)+1)/2 ≤ (E[G] S).sum z + (δ[G] S).sum z
  rw [ha,hb]
  have hl' : (S.ncard : ℝ)+1 ≤ 2*((a:ℝ)+b) := by exact_mod_cast hl
  linarith

private lemma convex_system : Convex ℝ (edge_cover_perfect_formulation G) := by
  intro x hx y hy a b ha hb hab
  have avg (u v k : ℝ) (hu : k ≤ u) (hv : k ≤ v) : k ≤ a*u + b*v := by
    calc
      k = a*k + b*k := by rw [← add_mul,hab,one_mul]
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hu ha) (mul_le_mul_of_nonneg_left hv hb)
  have h (U : Finset G.edgeSet) : U.sum (a • x + b • y) = a*U.sum x + b*U.sum y := by
    simp [Finset.sum_add_distrib,Finset.mul_sum]
  refine ⟨?_,?_,?_⟩
  · intro e
    change 0 ≤ a*x e + b*y e ∧ a*x e + b*y e ≤ 1
    exact ⟨avg _ _ _ (hx.1 e).1 (hy.1 e).1,by
      nlinarith [mul_le_mul_of_nonneg_left (hx.1 e).2 ha,mul_le_mul_of_nonneg_left (hy.1 e).2 hb]⟩
  · intro v
    rw [h]
    exact avg _ _ _ (hx.2.1 v) (hy.2.1 v)
  · intro S hS
    rw [h,h,add_add_add_comm,← mul_add,← mul_add]
    exact avg _ _ _ (hx.2.2 S hS) (hy.2.2 S hS)

end Cover429

/-- Exercise 4.29 (2). The edge-cover polytope of `G` is exactly the polyhedron cut out in the
edge space of `G` by the box constraints `0 ≤ x_e ≤ 1`, the vertex-incidence inequalities
`x(δ(v)) ≥ 1` for every vertex `v`, and the odd-set inequalities
`(|S| + 1) / 2 ≤ x(E[S]) + x(δ(S))` for every odd-cardinality vertex set `S`. -/
theorem edge_cover_polytope_eq_perfect_formulation :
    edge_cover_polytope G = edge_cover_perfect_formulation G := by
  refine Set.Subset.antisymm (convexHull_min ?_ (Cover429.convex_system G))
    (fun x hx => Cover429.reverse_cover G x hx)
  rintro _ ⟨C,hC,rfl⟩
  exact Cover429.cover_valid G C hC

end PolytopeTheorem

end Exercise_4_29
