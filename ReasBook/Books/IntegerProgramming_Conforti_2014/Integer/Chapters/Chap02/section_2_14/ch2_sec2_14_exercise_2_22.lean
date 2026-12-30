/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap02.section_2_14.ch2_sec2_14_definition_2_61
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap02.section_2_14.ch2_sec2_14_exercise_2_12

/-! Exercise 2.22. Projection onto spanning trees and optimal leaf count. -/
open scoped Classical
noncomputable section
namespace SimpleGraph.SpanningTreeWithLeaves
open EdgeBlocking
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
variable {T : Finset G.edgeSet}

def inside (T : Finset G.edgeSet) (S : Finset V) := G.inducedEdgeFinset (S : Set V) ∩ T
lemma inside_iff (T : Finset G.edgeSet) (S : Finset V) (e : G.edgeSet) :
    e ∈ inside T S ↔ e.1.out.1 ∈ S ∧ e.1.out.2 ∈ S ∧ e ∈ T := by
  rw [inside,Finset.mem_inter,mem_inducedEdgeFinset_iff]
  conv_lhs => rw [← repr_edge e,Subgraph.mem_edgeSet]
  simp [Subgraph.induce,ends e,and_assoc]

lemma size (T : Finset G.edgeSet) : Nat.card (graph T).edgeSet = T.card := by
  let eq : T ≃ (graph T).edgeSet := {
    toFun := fun e => ⟨e.1.val,(edge_iff T e.1).mpr e.2⟩
    invFun := fun e => ⟨⟨e.1,edgeSet_mono (subgraph T) e.2⟩,(edge_iff T _).mp e.2⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  rw [Nat.card_congr eq.symm,Nat.card_eq_fintype_card,Fintype.card_coe]

/-- Grow a nonempty vertex set across a crossing tree edge. The number of
induced edges increases by at least one each time. -/
lemma grow (h : (graph T).Connected) (S : Finset V) (hs : S.Nonempty) :
    (inside T S).card + Fintype.card V ≤ T.card + S.card := by
  by_cases full : S = Finset.univ
  · rw [full,Finset.card_univ]
    exact Nat.add_le_add_right (Finset.card_le_card Finset.inter_subset_right) _
  obtain ⟨a,ha⟩ := hs
  obtain ⟨b,hb⟩ : ∃ b, b ∉ S := by
    by_contra! all
    exact full (Finset.eq_univ_of_forall all)
  let f := fun v => if v ∈ S then (1 : ZMod 2) else 0
  have ne : f a ≠ f b := by simp [f,ha,hb]
  obtain ⟨e,he⟩ := ((reach T a b).mpr (h a b)).hits _ ⟨f,ne,rfl⟩
  obtain ⟨d,t⟩ := Finset.mem_inter.mp he
  have z := (crosses f e).mp d
  obtain ⟨v,out,one,two⟩ : ∃ v, v ∉ S ∧ e.1.out.1 ∈ insert v S ∧ e.1.out.2 ∈ insert v S := by
    by_cases p : e.1.out.1 ∈ S
    · exact ⟨e.1.out.2,fun q => z (by simp [f,p,q]),by simp [p],by simp⟩
    · have q : e.1.out.2 ∈ S := by by_contra q; exact z (by simp [f,p,q])
      exact ⟨e.1.out.1,p,by simp,by simp [q]⟩
  have lt : (inside T S).card < (inside T (insert v S)).card := by
    apply Finset.card_lt_card
    constructor
    · intro j hj
      obtain ⟨x,y,m⟩ := (inside_iff _ _ _).mp hj
      exact (inside_iff _ _ _).mpr ⟨Finset.mem_insert_of_mem x,Finset.mem_insert_of_mem y,m⟩
    · intro sub
      obtain ⟨x,y,_⟩ := (inside_iff _ _ _).mp (sub ((inside_iff _ _ _).mpr ⟨one,two,t⟩))
      exact z (by simp [f,x,y])
  have ih := grow h (insert v S) (Finset.insert_nonempty _ _)
  rw [Finset.card_insert_of_notMem out] at ih
  omega
termination_by Fintype.card V - S.card
decreasing_by
  have l := Finset.card_le_univ (insert v S)
  rw [Finset.card_insert_of_notMem out] at l ⊢
  omega

lemma tree_iff [Nonempty V] :
    (graph T).IsTree ↔ T.card + 1 = Fintype.card V ∧
      ∀ S : Finset V, 2 ≤ S.card → (inside T S).card + 1 ≤ S.card := by
  rw [isTree_iff_connected_and_card,size,Nat.card_eq_fintype_card]
  constructor
  · rintro ⟨conn,ct⟩
    refine ⟨ct,fun S hs => ?_⟩
    have := grow conn S (Finset.card_pos.mp (by omega))
    omega
  rintro ⟨ct,bound⟩
  have all (S : Finset V) (hs : S.Nonempty) : (inside T S).card + 1 ≤ S.card := by
    by_cases b : 2 ≤ S.card
    · exact bound S b
    have one := Finset.card_pos.mpr hs
    have eq : S.card = 1 := by omega
    obtain ⟨v,rfl⟩ := Finset.card_eq_one.mp eq
    have e : inside T {v} = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro i hi
      obtain ⟨a,b,_⟩ := (inside_iff _ _ _).mp hi
      exact (ends i).ne ((Finset.mem_singleton.mp a).trans (Finset.mem_singleton.mp b).symm)
    simp [e]
  refine ⟨Connected.mk fun a b => ?_,ct⟩
  by_contra out
  let S := Finset.univ.filter fun v => (graph T).Reachable a v
  have ha : a ∈ S := by simp [S]
  have hb : b ∈ Sᶜ := by simp [S,out]
  have sub : T ⊆ inside T S ∪ inside T Sᶜ := by
    intro e he
    have adj : (graph T).Adj e.1.out.1 e.1.out.2 := by
      rw [← mem_edgeSet,repr_edge]
      exact (edge_iff _ _).mpr he
    have iff : e.1.out.1 ∈ S ↔ e.1.out.2 ∈ S := by
      simp only [S,Finset.mem_filter,Finset.mem_univ,true_and]
      exact ⟨fun x => x.trans adj.reachable,fun y => y.trans adj.symm.reachable⟩
    by_cases h : e.1.out.1 ∈ S
    · exact Finset.mem_union_left _ ((inside_iff _ _ _).mpr ⟨h,iff.mp h,he⟩)
    exact Finset.mem_union_right _ ((inside_iff _ _ _).mpr
      ⟨Finset.mem_compl.mpr h,Finset.mem_compl.mpr (mt iff.mpr h),he⟩)
  have lower := (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
  have x := all S ⟨a,ha⟩
  have y := all Sᶜ ⟨b,hb⟩
  have := Finset.card_add_card_compl S
  omega

def mark {ι : Type*} [DecidableEq ι] (S : Finset ι) (i : ι) : ℝ :=
  if i ∈ S then 1 else 0

lemma count {ι : Type*} [DecidableEq ι] (A B : Finset ι) :
    ∑ i ∈ A, mark B i = ((A ∩ B).card : ℝ) := by
  unfold mark
  rw [← Finset.sum_filter,Finset.filter_mem_eq_inter]
  simp

lemma decode {ι : Type*} [Fintype ι] [DecidableEq ι] {x : ι → ℝ}
    (h : ∀ i, x i = 0 ∨ x i = 1) : ∃ S, x = mark S := by
  refine ⟨Finset.univ.filter (fun i => x i = 1),?_⟩
  funext i
  rcases h i with a|a <;> simp [mark,a]

def leaves (T : Finset G.edgeSet) : Finset V :=
  Finset.univ.filter fun v => (incidentEdgeFinset G v ∩ T).card ≤ 1

lemma score (S : Finset V) : objective (mark S) = S.card := by
  simpa [objective] using count Finset.univ S

lemma projection (hg : G.Connected) {L : Finset V} :
    feasible G (mark T) (mark L) ↔ (graph T).IsTree ∧ L ⊆ leaves T := by
  letI := hg.nonempty
  have cover (I : Fintype G.edgeSet) : (@Finset.univ _ I ∩ T) = T := by
    letI := I
    exact Finset.univ_inter _
  rw [tree_iff,feasible,constraints]
  constructor
  · rintro ⟨_,num,ind,leaf,_,_⟩
    rw [count,cover] at num
    refine ⟨⟨?_,?_⟩,?_⟩
    · exact_mod_cast (show (T.card : ℝ) + 1 = Fintype.card V by linarith)
    · intro S hs
      have h := ind S hs
      rw [count] at h
      unfold inside
      exact_mod_cast (show ((G.inducedEdgeFinset S ∩ T).card : ℝ) + 1 ≤ S.card by linarith)
    · intro v hv
      have h := leaf v
      rw [count,show mark L v = 1 from if_pos hv] at h
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by
        exact_mod_cast (show ((incidentEdgeFinset G v ∩ T).card : ℝ) ≤ 1 by linarith)⟩
  · rintro ⟨⟨num,ind⟩,leaf⟩
    refine ⟨hg,?_,?_,?_,?_,?_⟩
    · rw [count,cover]
      linarith [show (T.card : ℝ) + 1 = Fintype.card V by exact_mod_cast num]
    · intro S hs
      rw [count]
      have h : ((G.inducedEdgeFinset S ∩ T).card : ℝ) + 1 ≤ S.card := by
        exact_mod_cast ind S hs
      linarith
    · intro v
      rw [count]
      by_cases h : v ∈ L
      · rw [show mark L v = 1 from if_pos h]
        have l : ((incidentEdgeFinset G v ∩ T).card : ℝ) ≤ 1 := by
          exact_mod_cast (Finset.mem_filter.mp (leaf h)).2
        linarith
      rw [show mark L v = 0 from if_neg h,mul_zero,add_zero]
      exact_mod_cast (Finset.card_le_card (Finset.inter_subset_left
        (s₁ := incidentEdgeFinset G v) (s₂ := T)))
    · intro e; unfold mark; split <;> simp
    · intro v; unfold mark; split <;> simp

/-- The optimum is attained. The two characterizations below give both
directions of the correspondence, including saturation of all leaf flags. -/
theorem optimum_exists (hg : G.Connected) : ∃ r, IsGreatest (objectiveValues G) r := by
  let trees := Finset.univ.filter (fun T : Finset G.edgeSet => (graph T).IsTree)
  obtain ⟨H,h,hT⟩ := hg.exists_isTree_le
  have nonempty : trees.Nonempty :=
    ⟨edgeSubset G H,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by rw [graph_eq h]; exact hT⟩⟩
  obtain ⟨T,t,m⟩ := Finset.exists_max_image trees (fun S => (leaves S).card) nonempty
  refine ⟨objective (mark (leaves T)),⟨mark T,mark (leaves T),
    (projection hg).mpr ⟨(Finset.mem_filter.mp t).2,Finset.Subset.refl _⟩,rfl⟩,?_⟩
  rintro r ⟨x,z,hx,eq⟩
  obtain ⟨S,rfl⟩ := decode hx.2.2.2.2.1
  obtain ⟨L,rfl⟩ := decode hx.2.2.2.2.2
  obtain ⟨s,l⟩ := (projection hg).mp hx
  have b := (Finset.card_le_card l).trans (m S (Finset.mem_filter.mpr ⟨Finset.mem_univ _,s⟩))
  subst r
  rw [score,score]
  exact_mod_cast b

theorem exercise_2_22 {x : G.edgeSet → ℝ} {z : V → ℝ} (hg : G.Connected) :
    feasible G x z ∧ IsGreatest (objectiveValues G) (objective z) ↔
      ∃ T : Finset G.edgeSet, (graph T).IsTree ∧ x = mark T ∧ z = mark (leaves T) ∧
        ∀ S : Finset G.edgeSet, (graph S).IsTree → (leaves S).card ≤ (leaves T).card := by
  constructor
  · rintro ⟨h,opt⟩
    obtain ⟨T,rfl⟩ := decode h.2.2.2.2.1
    obtain ⟨L,rfl⟩ := decode h.2.2.2.2.2
    obtain ⟨tree,sub⟩ := (projection hg).mp h
    have best (S : Finset G.edgeSet) (s : (graph S).IsTree) : (leaves S).card ≤ L.card := by
      have b := opt.2 (show objective (mark (leaves S)) ∈ objectiveValues G from
        ⟨mark S,mark (leaves S),(projection hg).mpr ⟨s,Finset.Subset.refl _⟩,rfl⟩)
      rw [score,score] at b
      exact_mod_cast b
    have eq := Finset.eq_of_subset_of_card_le sub (best T tree)
    exact ⟨T,tree,rfl,congrArg mark eq,fun S s => (best S s).trans (Finset.card_le_card sub)⟩
  · rintro ⟨T,tree,rfl,rfl,best⟩
    have h := (projection hg (T := T) (L := leaves T)).mpr ⟨tree,Finset.Subset.refl _⟩
    refine ⟨h,⟨_,_,h,rfl⟩,?_⟩
    rintro r ⟨x,z,hx,eq⟩
    obtain ⟨S,rfl⟩ := decode hx.2.2.2.2.1
    obtain ⟨L,rfl⟩ := decode hx.2.2.2.2.2
    obtain ⟨s,l⟩ := (projection hg).mp hx
    subst r
    rw [score,score]
    exact_mod_cast (Finset.card_le_card l).trans (best S s)

lemma leaves_iff (v : V) :
    v ∈ leaves T ↔ (graph T).degree v ≤ 1 := by
  have h : incidentEdgeFinset G v ∩ T = T.filter (fun e => v ∈ e.val) := by
    ext e
    rw [Finset.mem_inter,mem_incidentEdgeFinset_iff,Finset.mem_filter,and_comm]
  rw [leaves,Finset.mem_filter,h,incidence_count,Nat.card_eq_fintype_card,
    card_incidenceSet_eq_degree]
  simp

theorem degree_one_iff [Nontrivial V] (h : (graph T).IsTree) (v : V) :
    v ∈ leaves T ↔ (graph T).degree v = 1 := by
  rw [leaves_iff]
  have := h.connected.preconnected.degree_pos_of_nontrivial v
  omega

theorem singleton_exception [Unique V] (T : Finset G.edgeSet) (v : V) :
    v ∈ leaves T ∧ (graph T).degree v = 0 := by
  rw [leaves_iff,degree_eq_zero_of_subsingleton]
  simp

end SimpleGraph.SpanningTreeWithLeaves
