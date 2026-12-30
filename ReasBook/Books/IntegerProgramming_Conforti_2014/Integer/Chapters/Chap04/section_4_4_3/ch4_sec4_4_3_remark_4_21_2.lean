/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap04.section_4_4_3.ch4_sec4_4_3_remark_4_21

noncomputable section
open SimpleGraph
open SimpleGraph.Subgraph (IsMinimumWeightMatchingOfCardinality matchingWeight)
open scoped symmDiff
open Classical

universe u

variable {V : Type u} [Finite V] {G : SimpleGraph V} {U W : Set V}
    {M N : G.Subgraph} {u v : V}

namespace Hungarian

/-- A directed simple path uses each edge once. Its length is the signed sum
over those edges, independent of the enumeration. -/
def pathCost (w : Sym2 V → ℝ) (M : G.Subgraph) (p : G.Walk u v) : ℝ :=
  ∑ e ∈ p.edgeSet.toFinset, signed M w e

omit [Finite V] in
private lemma opposite_side {p : G.Walk u v} (hUW : G.IsBipartiteWith U W)
    (hp : p.IsMatchingAugmenting M) (hu : u ∈ U) : v ∈ W := by
  have hpos : 0 < p.length := Nat.pos_of_ne_zero (fun h ↦ hp.not_nil
    (Walk.length_eq_zero_iff.mp h))
  have h := auxiliary_arcs_of_is_matching_augmenting G hUW hp hu (p.length - 1) (by omega)
  rw [Nat.sub_add_cancel hpos, Walk.getVert_length] at h
  rcases h with h | h
  · exact h.2.1
  · exact (hp.end_uncovered (M.mem_support.mpr ⟨_, h.2.2.symm⟩)).elim

omit [Finite V] in
/-- Orient an augmenting path in the direction from an uncovered U-vertex to
an uncovered W-vertex without changing its edge set. -/
lemma orient_augmenting_path {p : G.Walk u v} (hUW : G.IsBipartiteWith U W)
    (hp : p.IsMatchingAugmenting M) :
    ∃ (x y : V) (q : G.Walk x y), matching_auxiliary_digraph_path G U W M q ∧
      q.edgeSet = p.edgeSet := by
  rcases hUW.mem_of_adj (p.adj_snd hp.not_nil) with h | h
  · exact ⟨u, v, p, (is_matching_augmenting_iff_auxiliary_digraph_path G hUW p).mp
      ⟨hp, h.1, opposite_side hUW hp h.1⟩, rfl⟩
  · have hv := opposite_side hUW.symm hp h.1
    have hr : p.reverse.IsMatchingAugmenting M := by
      refine ⟨⟨hp.isPath.reverse, ?_⟩, fun hn ↦ hp.not_nil (Walk.nil_reverse.mp hn),
        hp.end_uncovered, hp.start_uncovered⟩
      rw [Walk.toSubgraph_reverse]
      exact hp.alternating
    exact ⟨v, u, p.reverse, (is_matching_augmenting_iff_auxiliary_digraph_path G hUW _).mp
      ⟨hr, hv, h.1⟩, p.edgeSet_reverse⟩

/-- On an augmenting path in M Δ N every path vertex has its N-edge on the
path. Hence toggling the path in N leaves a matching, even at the endpoints. -/
lemma reverse_exchange_matching {p : G.Walk u v} (hM : M.IsMatching) (hN : N.IsMatching)
    (hp : p.IsMatchingAugmenting M) (hs : p.edgeSet ⊆ M.edgeSet ∆ N.edgeSet) :
    (Walk.augment_matching N p).IsMatching := by
  have hcov (x : V) (hx : x ∈ p.toSubgraph.verts) :
      ∃ y, N.Adj x y ∧ s(x, y) ∈ p.edgeSet := by
    obtain ⟨hmatch, hv⟩ := Walk.newPathPiece_isMatching_and_verts hM hp
    rw [← hv] at hx
    obtain ⟨y, hxy, _⟩ := hmatch hx
    have he := Subgraph.mem_edgeSet.mpr hxy
    rw [Walk.augmentPathPiece_edgeSet_eq_pathDiff] at he
    refine ⟨y, ?_, he.1⟩
    rcases hs he.1 with h | h
    · exact (he.2 h.1).elim
    · exact h.1
  have hlocal (x y : V) (hxy : (Walk.augment_matching N p).Adj x y) :
      (x ∈ p.toSubgraph.verts → M.Adj x y) ∧
      (x ∉ p.toSubgraph.verts → N.Adj x y) := by
    have he := Subgraph.mem_edgeSet.mpr hxy
    rw [Walk.augmentMatching_edgeSet_eq_symmDiff] at he
    rcases he with he | he
    · refine ⟨fun hx ↦ ?_, fun _ ↦ he.1⟩
      obtain ⟨z, hz, hz'⟩ := hcov x hx
      have hyz : y = z := hN.eq_of_adj_left he.1 hz
      exact (he.2 (hyz.symm ▸ hz')).elim
    · have hx : x ∈ p.toSubgraph.verts :=
        Subgraph.mem_verts_of_mem_edge (by rw [Walk.edgeSet_toSubgraph]; exact he.1)
          (by simp : x ∈ s(x, y))
      refine ⟨fun _ ↦ ?_, fun hn ↦ (hn hx).elim⟩
      rcases hs he.1 with h | h
      · exact h.1
      · exact (he.2 h.1).elim
  intro x hx
  change x ∈ (Walk.augment_matching N p).spanningCoe.support at hx
  obtain ⟨y, hy⟩ := hx
  refine ⟨y, hy, fun z hz ↦ ?_⟩
  by_cases h : x ∈ p.toSubgraph.verts
  · exact hM.eq_of_adj_left ((hlocal x z hz).1 h) ((hlocal x y hy).1 h)
  · exact hN.eq_of_adj_left ((hlocal x z hz).2 h) ((hlocal x y hy).2 h)

/-- The two toggles have opposite weight increments. For unit weights this
also gives the exact change of cardinality. -/
lemma reverse_exchange_weight (w : Sym2 V → ℝ) {p : G.Walk u v}
    (hs : p.edgeSet ⊆ M.edgeSet ∆ N.edgeSet) :
    matchingWeight w (Walk.augment_matching N p) = matchingWeight w N - pathCost w M p := by
  rw [weight_exchange w Walk.augmentMatching_edgeSet_eq_symmDiff, sub_eq_add_neg,
    pathCost, ← Finset.sum_neg_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro e he
  rcases hs (Set.mem_toFinset.mp he) with h | h
  · simp [signed, h.1, h.2]
  · simp [signed, h.1, h.2]

lemma reverse_exchange_card {p : G.Walk u v} (hM : M.IsMatching)
    (hp : p.IsMatchingAugmenting M) (hs : p.edgeSet ⊆ M.edgeSet ∆ N.edgeSet)
    (hc : N.edgeSet.ncard = M.edgeSet.ncard + 1) :
    (Walk.augment_matching N p).edgeSet.ncard = M.edgeSet.ncard := by
  have ha := weight_exchange (fun _ ↦ (1 : ℝ))
    (Walk.augmentMatching_edgeSet_eq_symmDiff (M := M) (p := p))
  have hb := reverse_exchange_weight (fun _ ↦ (1 : ℝ)) hs
  rw [weight_one, weight_one, Walk.ncard_edgeSet_augment_matching hM hp] at ha
  rw [weight_one, weight_one, hc, pathCost] at hb
  exact_mod_cast (show ((Walk.augment_matching N p).edgeSet.ncard : ℝ) =
    (M.edgeSet.ncard : ℝ) by linarith)

end Hungarian

open Hungarian

/-- Shortest among the directed paths for the current matching only. -/
def IsMinimumLengthAugmentingPath (U W : Set V) (M : G.Subgraph)
    (w : Sym2 V → ℝ) (p : G.Walk u v) : Prop :=
  matching_auxiliary_digraph_path G U W M p ∧
    ∀ {x y} (q : G.Walk x y), matching_auxiliary_digraph_path G U W M q →
      pathCost w M p ≤ pathCost w M q

/-- Observation 4.22. The matching obtained by toggling the shortest directed
augmenting path is minimum among all matchings of cardinality k+1. -/
theorem shortest_augmenting_path_extension_is_minimum_weight_matching
    {k : ℕ} (w : Sym2 V → ℝ) (p : G.Walk u v)
    (hUW : G.IsBipartiteWith U W) (hM : IsMinimumWeightMatchingOfCardinality w k M)
    (hp : IsMinimumLengthAugmentingPath U W M w p) :
    IsMinimumWeightMatchingOfCardinality w (k + 1) (Walk.augment_matching M p) := by
  have haug := ((is_matching_augmenting_iff_auxiliary_digraph_path G hUW p).mpr hp.1).1
  refine ⟨Walk.augment_matching_isMatching hM.isMatching haug, ?_, ?_⟩
  · rw [Walk.ncard_edgeSet_augment_matching hM.isMatching haug, hM.card]
  intro N hN hc
  have hcard : N.edgeSet.ncard = M.edgeSet.ncard + 1 := by rw [hM.card, hc]
  obtain ⟨x, y, q, hq, hs⟩ := Subgraph.exists_augmenting_path_in_symmDiff
    hM.isMatching hN (by omega)
  obtain ⟨a, b, r, hr, he⟩ := orient_augmenting_path hUW hq
  have hcost : pathCost w M p ≤ pathCost w M q := by
    simpa only [pathCost, he] using hp.2 r hr
  have hle := hM.minimum _ (reverse_exchange_matching hM.isMatching hN hq hs)
    ((reverse_exchange_card hM.isMatching hq hs hcard).trans hM.card)
  rw [reverse_exchange_weight w hs] at hle
  rw [weight_exchange w Walk.augmentMatching_edgeSet_eq_symmDiff]
  exact (add_le_add le_rfl hcost).trans (le_sub_iff_add_le.mp hle)
