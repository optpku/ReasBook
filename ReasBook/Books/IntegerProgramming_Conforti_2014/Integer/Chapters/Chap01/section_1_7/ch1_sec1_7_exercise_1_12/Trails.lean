/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import Mathlib

/-! The undirected graph in Exercise 1.12 (v) can have isolated vertices.
We prove the sufficiency direction by taking a longest closed trail and
inserting a nonempty closed trail from the even residual edge set. -/
namespace ChapterOneCheck.Euler
open Finset SimpleGraph Relation
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {a b : V} {S T : Finset (Sym2 V)}

def Uses (G : SimpleGraph V) (a b : V) (S : Finset (Sym2 V)) :=
  ∃ p : G.Walk a b, p.IsTrail ∧ ∀ e, e ∈ p.edges ↔ e ∈ S

omit [DecidableEq V] [Fintype V] in
lemma empty (G : SimpleGraph V) (a : V) : Uses G a a ∅ :=
  ⟨.nil,by simp,by simp⟩

omit [DecidableEq V] [Fintype V] in
lemma maximal (T : Finset (Sym2 V)) (P : Finset (Sym2 V) → Prop) (h : P ∅) :
    ∃ S ⊆ T, P S ∧ ∀ U ⊆ T, P U → U.card ≤ S.card := by
  classical
  obtain ⟨S,hs,hm⟩ := (T.powerset.filter P).exists_max_image Finset.card
    ⟨∅,mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),h⟩⟩
  exact ⟨S,mem_powerset.mp (mem_filter.mp hs).1,(mem_filter.mp hs).2,
    fun U hu hp => hm U (mem_filter.mpr ⟨mem_powerset.mpr hu,hp⟩)⟩

def deg (S : Finset (Sym2 V)) (x : V) := (S.filter (x ∈ ·)).card

omit [Fintype V] [DecidableRel G.Adj] in
lemma parity (h : Uses G a b S) (x : V) :
    Even (deg S x) ↔ a ≠ b → x ≠ a ∧ x ≠ b := by
  obtain ⟨p,hp,he⟩ := h
  have eq : S = hp.edgesFinset := by ext e; simp [he]
  rw [eq]
  convert! hp.even_countP_edges_iff x
  rw [← Multiset.coe_countP, Multiset.countP_eq_card_filter]
  rfl

omit [Fintype V] in
lemma remaining (hst : S ⊆ T) (x : V) :
    deg (T \ S) x + deg S x = deg T x := by
  unfold deg
  rw [← card_union_of_disjoint (Disjoint.mono (filter_subset _ _) (filter_subset _ _)
    sdiff_disjoint), ← filter_union, sdiff_union_of_subset hst]

omit [Fintype V] in
lemma touch (x : V) : 0 < deg S x ↔ ∃ y, s(x,y) ∈ S := by
  simp only [deg,card_pos,Finset.Nonempty,mem_filter,Sym2.mem_iff_exists]
  constructor
  · rintro ⟨e,h,y,rfl⟩
    exact ⟨y,h⟩
  · rintro ⟨y,h⟩
    exact ⟨_,h,y,rfl⟩

/-- A longest trail ending at a cannot be extended at its start. -/
lemma circuit (ht : T ⊆ G.edgeFinset) (even : ∀ x, Even (deg T x)) (ha : 0 < deg T a) :
    ∃ S ⊆ T, Uses G a a S ∧ S.Nonempty := by
  obtain ⟨S,hs,⟨b,hb⟩,hm⟩ := maximal T (fun U => ∃ u, Uses G u a U) ⟨a,empty G a⟩
  have sat : deg S b = deg T b := by
    have eq := remaining hs b
    by_contra h
    obtain ⟨y,hy⟩ := (touch b).mp (show 0 < deg (T \ S) b by omega)
    rw [Sym2.eq_swap] at hy
    obtain ⟨hy,hn⟩ := mem_sdiff.mp hy
    have adj : G.Adj y b := mem_edgeFinset.mp (ht hy)
    obtain ⟨p,hp,he⟩ := hb
    have hu : Uses G y a (insert s(y,b) S) := by
      refine ⟨.cons adj p,(Walk.isTrail_cons _ _).mpr ⟨hp,mt (he _).mp hn⟩,?_⟩
      intro e
      simp [he]
    have := hm _ (insert_subset hy hs) ⟨y,hu⟩
    rw [card_insert_of_notMem hn] at this
    omega
  have e := (parity hb b).mp (sat.symm ▸ even b : Even (deg S b))
  have hba : b = a := by by_contra h; exact (e h).1 rfl
  subst b
  obtain ⟨y,hy⟩ := (touch a).mp (sat.symm ▸ ha : 0 < deg S a)
  exact ⟨S,hs,hb,_,hy⟩

omit [Fintype V] [DecidableRel G.Adj] in
lemma merge (hs : Uses G a a S) (ht : Uses G b b T) (hd : Disjoint S T)
    (hb : 0 < deg S b) : Uses G b b (S ∪ T) := by
  obtain ⟨p,hp,ep⟩ := hs
  obtain ⟨q,hq,eq⟩ := ht
  obtain ⟨y,hy⟩ := (touch b).mp hb
  have hv := p.fst_mem_support_of_mem_edges ((ep _).mpr hy)
  let r := p.rotate b hv
  have hr : r.IsTrail := (Walk.isTrail_rotate hv).mpr hp
  have er (e) : e ∈ r.edges ↔ e ∈ S := (p.rotate_edges b hv).perm.mem_iff.trans (ep e)
  refine ⟨r.append q,?_,fun e => by simp [er,eq]⟩
  rw [Walk.isTrail_def,Walk.edges_append,List.nodup_append']
  exact ⟨hr.edges_nodup,hq.edges_nodup,
    fun {e} he he' => disjoint_left.mp hd ((er e).mp he) ((eq e).mp he')⟩


lemma degree_eq (x : V) : deg G.edgeFinset x = G.degree x := by
  rw [← G.card_incidenceFinset_eq_degree x, G.incidenceFinset_eq_filter]
  rfl

def Joined (G : SimpleGraph V) [DecidableRel G.Adj] :=
  ∀ x y, 0 < G.degree x → 0 < G.degree y → G.Reachable x y

/-- With a connected support, some unused edge meets the current trail,
unless that trail is empty. -/
lemma share (j : Joined G) (hs : S ⊆ G.edgeFinset) (h : (G.edgeFinset \ S).Nonempty) :
    ∃ x, 0 < deg (G.edgeFinset \ S) x ∧ (S = ∅ ∨ 0 < deg S x) := by
  obtain ⟨e,he⟩ := h
  obtain ⟨⟨u,v⟩,rfl⟩ := Sym2.mk_surjective e
  have h₁ : 0 < deg (G.edgeFinset \ S) u := (touch u).mpr ⟨v,he⟩
  by_cases hem : S = ∅
  · exact ⟨u,h₁,.inl hem⟩
  obtain ⟨f,hf⟩ := nonempty_iff_ne_empty.mpr hem
  obtain ⟨⟨a,b⟩,rfl⟩ := Sym2.mk_surjective f
  have pos {x y : V} (he : s(x,y) ∈ G.edgeFinset) : 0 < G.degree x :=
    (G.degree_pos_iff_exists_adj x).mpr ⟨y,mem_edgeFinset.mp he⟩
  have reach := (reachable_iff_reflTransGen a u).mp
    (j a u (pos (hs hf)) (pos (mem_sdiff.mp he).1))
  by_contra bad
  have follow {w : V} (p : ReflTransGen G.Adj a w) : 0 < deg S w := by
    induction p with
    | refl => exact (touch a).mpr ⟨b,hf⟩
    | @tail x y _ adj ih =>
      by_cases hy : s(x,y) ∈ S
      · rw [Sym2.eq_swap] at hy
        exact (touch y).mpr ⟨x,hy⟩
      · exact False.elim (bad ⟨x,(touch x).mpr ⟨y,mem_sdiff.mpr
          ⟨mem_edgeFinset.mpr adj,hy⟩⟩, .inr ih⟩)
  exact bad ⟨u,h₁,.inr (follow reach)⟩

def HasTour (G : SimpleGraph V) := ∃ a, ∃ p : G.Walk a a, p.IsEulerian

theorem criterion (G : SimpleGraph V) [DecidableRel G.Adj] :
    HasTour G ↔ Nonempty V ∧ (∀ x, Even (G.degree x)) ∧ Joined G := by
  constructor
  · rintro ⟨a,p,hp⟩
    have visit (x : V) (hx : 0 < G.degree x) : G.Reachable a x := by
      obtain ⟨y,hy⟩ := (G.degree_pos_iff_exists_adj x).mp hx
      have hv := p.fst_mem_support_of_mem_edges ((hp.mem_edges_iff (e := s(x,y))).mpr hy)
      exact (p.takeUntil x hv).reachable
    exact ⟨⟨a⟩,fun x => hp.even_degree_iff.mpr (by simp),
      fun x y hx hy => (visit x hx).symm.trans (visit y hy)⟩
  · rintro ⟨⟨a⟩,even,j⟩
    obtain ⟨S,hs,⟨b,hb⟩,hm⟩ := maximal G.edgeFinset (fun U => ∃ x, Uses G x x U)
      ⟨a,empty G a⟩
    have full : G.edgeFinset ⊆ S := by
      intro e he
      by_contra hn
      obtain ⟨x,hx,hxs⟩ := share j hs ⟨e,mem_sdiff.mpr ⟨he,hn⟩⟩
      have ev (y) : Even (deg (G.edgeFinset \ S) y) := by
        have h₁ := remaining hs y
        rw [degree_eq] at h₁
        have h₂ := (parity hb y).mpr (by simp)
        have h₃ := even y
        rw [Nat.even_iff] at h₂ h₃ ⊢
        omega
      obtain ⟨T,ht,hc,⟨f,hf⟩⟩ := circuit (G := G) sdiff_subset ev hx
      have hd : Disjoint S T := Disjoint.mono_right ht disjoint_sdiff_self_right
      have hst : Uses G x x (S ∪ T) := by
        rcases hxs with h|h
        · simpa [h] using hc
        · exact merge hb hc hd h
      have bound := hm _ (union_subset hs (ht.trans sdiff_subset)) ⟨x,hst⟩
      rw [card_union_of_disjoint hd] at bound
      have := card_pos.mpr (show T.Nonempty from ⟨f,hf⟩)
      omega
    obtain ⟨p,hp,ep⟩ := hb
    exact ⟨b,p,hp.isEulerian_of_forall_mem (fun e he => (ep e).mpr (full (mem_edgeFinset.mpr he)))⟩

end ChapterOneCheck.Euler
