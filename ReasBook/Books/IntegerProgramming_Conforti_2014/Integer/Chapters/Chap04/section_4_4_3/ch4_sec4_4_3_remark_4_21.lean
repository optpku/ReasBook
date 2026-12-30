/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import Mathlib
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap04.section_4_4_2.ch4_sec4_4_2_algorithm_4_4_2_extra_1
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap04.section_4_4_3.ch4_sec4_4_3_definition_4_4_3_extra_1
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap04.section_4_3_2.ch4_sec4_3_2_remark_4_13

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap04.section_4_4_1.ch4_sec4_4_1_theorem_4_20

noncomputable section

open SimpleGraph
open SimpleGraph.Subgraph (IsMinimumWeightMatchingOfCardinality matchingWeight)
open scoped symmDiff
open Classical

universe u

namespace Hungarian

variable {V : Type u} [Finite V] {G : SimpleGraph V} {U W : Set V} {M N : G.Subgraph}

/-- Edges of M are traversed backwards and contribute with a minus sign. -/
def signed {α : Type*} [Neg α] (M : G.Subgraph) (w : Sym2 V → α) (e : Sym2 V) : α :=
  if e ∈ M.edgeSet then -w e else w e

def length {α : Type*} [Neg α] (M : G.Subgraph) (U W : Set V) (w : Sym2 V → α)
    {x y : V} (_ : (matching_auxiliary_digraph G U W M).Edge x y) : α :=
  signed M w s(x, y)

lemma weight_sum {α : Type*} [AddCommMonoid α] (M : G.Subgraph) (w : Sym2 V → α) :
    matchingWeight w M = ∑ e ∈ M.edgeSet.toFinset, w e := by
  unfold matchingWeight
  rw [Subsingleton.elim (Fintype.ofFinite M.edgeSet) (inferInstance : Fintype M.edgeSet)]
  exact (Finset.sum_subtype (p := fun e ↦ e ∈ M.edgeSet) M.edgeSet.toFinset
    (by simp) w).symm

lemma weight_exchange {α : Type*} [AddCommGroup α] (w : Sym2 V → α)
    {S : Set (Sym2 V)} (hN : N.edgeSet = M.edgeSet ∆ S) :
    matchingWeight w N = matchingWeight w M + ∑ e ∈ S.toFinset, signed M w e := by
  letI := Fintype.ofFinite (Sym2 V)
  have hsum (T : Set (Sym2 V)) (f : Sym2 V → α) :
      ∑ e ∈ T.toFinset, f e = ∑ e, if e ∈ T then f e else 0 := by
    rw [← Finset.sum_filter]
    congr 1
    ext
    simp
  rw [weight_sum, weight_sum, hN, hsum, hsum, hsum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro e _
  by_cases h : e ∈ M.edgeSet <;> by_cases h' : e ∈ S <;> simp [symmDiff_def, h, h', signed]

lemma weight_one (M : G.Subgraph) :
    matchingWeight (fun _ ↦ (1 : ℝ)) M = M.edgeSet.ncard := by
  rw [weight_sum]
  rw [Set.ncard_eq_toFinset_card']; simp

/-- Form the subgraph supported by a specified subset of the graph edges. -/
def fromEdges (S : Set (Sym2 V)) (hs : S ⊆ G.edgeSet) : G.Subgraph where
  verts := {x | ∃ y, s(x, y) ∈ S}
  Adj x y := s(x, y) ∈ S
  adj_sub := fun h ↦ hs h
  edge_vert := fun h ↦ ⟨_, h⟩
  symm := by intro x y h; rwa [Sym2.eq_swap]

omit [Finite V] in
lemma fromEdges_edgeSet (S : Set (Sym2 V)) (hs : S ⊆ G.edgeSet) :
    (fromEdges S hs).edgeSet = S := by
  ext e
  induction e using Sym2.ind
  rfl

def incident (z : V) (e : Sym2 V) : ℝ := if z ∈ e then 1 else 0

lemma weight_incident (M : G.Subgraph) (z : V) :
    matchingWeight (incident z) M = (M.incidenceSet z).ncard := by
  rw [weight_sum]
  unfold incident
  rw [← Finset.sum_filter]
  have he : M.edgeSet.toFinset.filter (fun e ↦ z ∈ e) = (M.incidenceSet z).toFinset := by
    ext
    simp [Subgraph.incidenceSet]
  rw [he]
  rw [Set.ncard_eq_toFinset_card']; simp

lemma matching_incidence_le_one (hM : M.IsMatching) (x : V) :
    (M.incidenceSet x).ncard ≤ 1 := by
  apply (Set.ncard_le_one_iff (Set.toFinite _)).mpr
  rintro e f ⟨he, hxe⟩ ⟨hf, hxf⟩
  obtain ⟨y, rfl⟩ := Sym2.mem_iff_exists.mp hxe
  obtain ⟨z, rfl⟩ := Sym2.mem_iff_exists.mp hxf
  rw [hM.eq_of_adj_left (Subgraph.mem_edgeSet.mp he) (Subgraph.mem_edgeSet.mp hf)]

lemma matching_of_incidence_le_one {S : Set (Sym2 V)} {hs : S ⊆ G.edgeSet}
    (h : ∀ x, ((fromEdges S hs).incidenceSet x).ncard ≤ 1) :
    (fromEdges S hs).IsMatching := by
  rintro x ⟨y, hy⟩
  refine ⟨y, hy, fun z hz ↦ ?_⟩
  have he : s(x, z) = s(x, y) := (Set.ncard_le_one_iff (Set.toFinite _)).mp (h x)
    ⟨hz, by simp⟩ ⟨hy, by simp⟩
  rcases Sym2.eq_iff.mp he with h | h
  · exact h.2
  · exact h.2.trans h.1

section Directed

local notation "D" => matching_auxiliary_digraph G U W M


omit [Finite V] in
/-- An auxiliary edge determines its orientation uniquely. -/
private lemma no_reverse (hUW : G.IsBipartiteWith U W) {x y : V}
    (h : (D).Adj x y) (h' : (D).Adj y x) : False := by
  rcases h with ⟨hx, hy, _, hn⟩ | ⟨hx, hy, hm⟩ <;>
    rcases h' with ⟨hy', hx', _, hn'⟩ | ⟨hy', hx', hm'⟩
  · exact Set.disjoint_left.mp hUW.disjoint hx hx'
  · exact hn hm'.symm
  · exact hn' hm.symm
  · exact Set.disjoint_left.mp hUW.disjoint hx' hx

/-- The distinct heads of the arcs ensure the undirected edges also occur once. -/
lemma path_edges (hUW : G.IsBipartiteWith U W) {x y : V} (p : (D).Path x y)
    (hp : (@Quiver.Path.vertices V (D).toQuiver _ _ p).tail.Nodup) :
    ∃ S : Set (Sym2 V), S ⊆ G.edgeSet ∧
      (∀ e ∈ S, ∃ a b, (D).Adj a b ∧ b ∈ (@Quiver.Path.vertices V (D).toQuiver _ _ p).tail ∧ e = s(a, b)) ∧
      ∀ (α : Type) [AddCommGroup α] (w : Sym2 V → α),
        ∑ e ∈ S.toFinset, signed M w e = p.addWeight (length M U W w) := by
  letI : Quiver V := (D).toQuiver
  induction p with
  | nil => exact ⟨∅, Set.empty_subset _, by simp, by intros; simp [Digraph.Path.addWeight]⟩
  | @cons a b p e ih =>
    rw [Quiver.Path.vertices_cons, List.concat_eq_append,
      List.tail_append_of_ne_nil p.vertices_ne_nil] at hp ⊢
    obtain ⟨hprev, _, hd⟩ := List.nodup_append.mp hp
    obtain ⟨S, hs, hdir, hsum⟩ := ih hprev
    have hab : (D).Adj a b := e.down
    have hnew : s(a, b) ∉ S := by
      intro he
      obtain ⟨i, j, hij, hj, heq⟩ := hdir _ he
      rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hd _ hj _ (by simp) rfl
      · exact no_reverse hUW hab hij
    refine ⟨insert s(a, b) S, Set.insert_subset ?_ hs, ?_, ?_⟩
    · rcases hab with h | h
      · exact h.2.2.1
      · exact h.2.2.adj_sub
    · rintro f (rfl | hf)
      · exact ⟨a, b, hab, by simp, rfl⟩
      · obtain ⟨i, j, hij, hj, rfl⟩ := hdir f hf
        exact ⟨i, j, hij, by simp [hj], rfl⟩
    · intro α _ w
      simp only [Digraph.Path.addWeight, Quiver.Path.addWeight_cons] at hsum ⊢
      calc
        _ = ∑ f ∈ insert s(a, b) S.toFinset, signed M w f := by
          congr 1
          ext
          simp
        _ = _ := by
          rw [Finset.sum_insert (by simpa using hnew), hsum, add_comm]
          rfl

omit [Finite V] in
/-- Signed incident-edge weights are a potential difference. -/
private def potential (U : Set V) (z x : V) : ℝ :=
  if z = x then (if z ∈ U then 1 else -1) else 0

lemma incidence_length (hUW : G.IsBipartiteWith U W) (z : V) {x y : V} (p : (D).Path x y) :
    p.addWeight (length M U W (incident z)) = potential U z x - potential U z y := by
  letI : Quiver V := (D).toQuiver
  induction p with
  | nil => simp [Digraph.Path.addWeight]
  | @cons a b p e ih =>
    have hed : length M U W (incident z) e = potential U z a - potential U z b := by
      rcases (e.down : (D).Adj a b) with ⟨ha, hb, hg, hn⟩ | ⟨ha, hb, hm⟩
      · have hnU := Set.disjoint_right.mp hUW.disjoint hb
        have hne := hg.ne
        by_cases hza : z = a
        · subst z; simp [length, signed, Subgraph.mem_edgeSet, hn, incident, potential, ha, hne]
        · by_cases hzb : z = b
          · subst z; simp [length, signed, Subgraph.mem_edgeSet, hn, incident, potential, hnU, hza]
          · simp [length, signed, Subgraph.mem_edgeSet, hn, incident, potential, hza, hzb]
      · have hnU := Set.disjoint_right.mp hUW.disjoint ha
        have hne := hm.adj_sub.ne
        by_cases hza : z = a
        · subst z; simp [length, signed, Subgraph.mem_edgeSet, hm, incident, potential, hnU, hne]
        · by_cases hzb : z = b
          · subst z; simp [length, signed, Subgraph.mem_edgeSet, hm, incident, potential, hb, hza]
          · simp [length, signed, Subgraph.mem_edgeSet, hm, incident, potential, hza, hzb]
    simp only [Digraph.Path.addWeight, Quiver.Path.addWeight_cons] at ih ⊢
    rw [ih, hed]
    ring

end Directed
end Hungarian

open Hungarian

/-- Observation 4.21. The auxiliary directions and the signed lengths are fixed
by the bipartition and M. Toggling a circuit preserves all incidence counts. -/
theorem minimum_weight_matching_auxiliary_digraph_has_no_negative_length_circuit
    {V : Type u} [Finite V] (G : SimpleGraph V)
    (w : Sym2 V → ℝ) (k : ℕ) (U W : Set V) (M : G.Subgraph)
    (hUW : G.IsBipartiteWith U W)
    (hmin : IsMinimumWeightMatchingOfCardinality w k M) :
    (matching_auxiliary_digraph G U W M).HasNoNegativeLengthCircuit
      (Hungarian.length M U W w) := by
  intro x p hp
  obtain ⟨S, hs, _, hw⟩ := path_edges hUW p hp.2
  have hsub : M.edgeSet ∆ S ⊆ G.edgeSet := by
    rintro e (h | h)
    · exact M.edgeSet_subset h.1
    · exact hs h.1
  let N := fromEdges _ hsub
  have hN : N.edgeSet = M.edgeSet ∆ S := fromEdges_edgeSet _ _
  have heq (z : V) : (N.incidenceSet z).ncard = (M.incidenceSet z).ncard := by
    have h := weight_exchange (incident z) hN
    rw [hw, incidence_length hUW, sub_self, add_zero, weight_incident, weight_incident] at h
    exact_mod_cast h
  have hn : N.IsMatching := matching_of_incidence_le_one fun z ↦
    (heq z).le.trans (matching_incidence_le_one hmin.isMatching z)
  have hv : N.verts = M.verts := by
    have hv' (K : G.Subgraph) (hK : K.IsMatching) (z : V) :
        z ∈ K.verts ↔ 0 < (K.incidenceSet z).ncard := by
      rw [Set.ncard_pos]
      constructor
      · intro hz
        obtain ⟨y, hy, _⟩ := hK hz
        exact ⟨s(z, y), hy, by simp⟩
      · rintro ⟨e, he, hz⟩
        exact Subgraph.mem_verts_of_mem_edge he hz
    ext z
    rw [hv' N hn, hv' M hmin.isMatching, heq]
  have hc := Subgraph.matching_verts_ncard_eq_two_mul_edgeSet_ncard hn
  rw [hv, Subgraph.matching_verts_ncard_eq_two_mul_edgeSet_ncard hmin.isMatching, hmin.card] at hc
  have hle := hmin.minimum N hn (by omega)
  rw [weight_exchange w hN, hw] at hle
  exact nonneg_of_le_add_right hle
