/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap02.section_2_14.ch2_sec2_14_exercise_2_11
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap02.section_2_4.ch2_sec2_4_3_proposition_2_8.DoubleBlocker
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Trails

/-! Exercise 2.12. Cuts as binary vertex colourings. -/
open Clutter
open scoped Classical
noncomputable section
namespace SimpleGraph.EdgeBlocking

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
variable {E : Type*} [Fintype E] [DecidableEq E]

def mins (S : Set (Finset E)) := {t | Minimal (· ∈ S) t}

def pair (S T : Set (Finset E)) : Prop :=
  blocker Finset.univ S = T ∧ blocker Finset.univ T = S

lemma pair_of_blocker {S T : Set (Finset E)} (h : blocker Finset.univ S = T) :
    pair T (mins S) := by
  have b : blocker Finset.univ (mins S) = T := by
    rw [← h]
    have he : IsTransversal Finset.univ (mins S) = IsTransversal Finset.univ S := by
      ext t
      constructor
      · intro ht
        refine ⟨ht.subset_ground,fun s hs => ?_⟩
        obtain ⟨u,hu,m⟩ := exists_minimal_le_of_wellFoundedLT (· ∈ S) s hs
        obtain ⟨e,he⟩ := ht.hits u m
        exact ⟨e,Finset.inter_subset_inter hu (Finset.Subset.refl _) he⟩
      · exact fun ht => ⟨ht.subset_ground,fun s hs => ht.hits s hs.1⟩
    unfold blocker
    rw [he]
  refine ⟨?_,b⟩
  rw [← b]
  apply blocker_blocker_eq
  exact ⟨fun _ _ => Finset.subset_univ _, fun s hs t ht ne le =>
    ne (Finset.Subset.antisymm le (ht.2 hs.1 le))⟩

def graph (T : Finset G.edgeSet) : SimpleGraph V :=
  fromEdgeSet (Subtype.val '' (T : Set G.edgeSet))

lemma repr_edge (e : G.edgeSet) : s(e.1.out.1,e.1.out.2) = e.val := e.1.out_eq

lemma ends (e : G.edgeSet) : G.Adj e.1.out.1 e.1.out.2 :=
  by rw [← mem_edgeSet,repr_edge e]; exact e.property

lemma edge_iff (T : Finset G.edgeSet) (e : G.edgeSet) :
    e.1 ∈ (graph T).edgeSet ↔ e ∈ T := by
  rw [graph,edgeSet_fromEdgeSet]
  constructor
  · rintro ⟨⟨a,ha,h⟩,_⟩
    exact Subtype.ext h ▸ (show a ∈ T from ha)
  · exact fun h => ⟨⟨e,h,rfl⟩,G.not_isDiag_of_mem_edgeSet e.property⟩

lemma subgraph (T : Finset G.edgeSet) : graph T ≤ G := by
  intro x y h
  obtain ⟨⟨e,_,he⟩,_⟩ := h
  exact by rw [← mem_edgeSet,← he]; exact e.property

def diff (f : V → ZMod 2) (e : G.edgeSet) : ZMod 2 :=
  f e.1.out.1 - f e.1.out.2

def cut (G : SimpleGraph V) (f : V → ZMod 2) : Finset G.edgeSet :=
  Finset.univ.filter fun e => diff f e ≠ 0

def sepCuts (G : SimpleGraph V) (s t : V) :=
  {A | ∃ f : V → ZMod 2, f s ≠ f t ∧ cut G f = A}

def cuts (G : SimpleGraph V) : Set (Finset G.edgeSet) :=
  {A | ∃ s t, A ∈ sepCuts G s t}

lemma crosses (f : V → ZMod 2) (e : G.edgeSet) :
    e ∈ cut G f ↔ f e.1.out.1 ≠ f e.1.out.2 := by simp [cut,diff,sub_eq_zero]

lemma cut_hit (T : Finset G.edgeSet) (f : V → ZMod 2) :
    (cut G f ∩ T).Nonempty ↔ ∃ a b, (graph T).Adj a b ∧ f a ≠ f b := by
  constructor
  · rintro ⟨e,he⟩
    obtain ⟨a,b⟩ := Finset.mem_inter.mp he
    refine ⟨_,_,?_,(crosses f e).mp a⟩
    rw [← mem_edgeSet,repr_edge e]
    exact (edge_iff T e).mpr b
  · rintro ⟨a,b,hab,h⟩
    obtain ⟨⟨e,t,eq⟩,_⟩ := hab
    refine ⟨e,Finset.mem_inter.mpr ⟨(crosses f e).mpr ?_,t⟩⟩
    rcases Sym2.eq_iff.mp ((repr_edge e).trans eq) with ⟨u,v⟩|⟨u,v⟩
    · rwa [u,v]
    · rw [u,v]; exact Ne.symm h

lemma reach (T : Finset G.edgeSet) (s t : V) :
    IsTransversal Finset.univ (sepCuts G s t) T ↔ (graph T).Reachable s t := by
  constructor
  · intro h
    by_contra out
    let f := fun v => if (graph T).Reachable s v then (1 : ZMod 2) else 0
    have ne : f s ≠ f t := by simp [f,out]
    obtain ⟨a,b,ab,d⟩ := (cut_hit T f).mp (h.hits _ ⟨f,ne,rfl⟩)
    have eq : (graph T).Reachable s a ↔ (graph T).Reachable s b :=
      ⟨fun ha => ha.trans ab.reachable,fun hb => hb.trans ab.symm.reachable⟩
    exact d (by simp [f,eq])
  · rintro ⟨p⟩
    refine ⟨Finset.subset_univ _,?_⟩
    rintro _ ⟨f,d,rfl⟩
    rw [cut_hit]
    by_contra! h
    apply d
    clear d
    induction p with
    | nil => rfl
    | cons ab _ ih => exact (h _ _ ab).trans ih

lemma connected [Nonempty V] (T : Finset G.edgeSet) :
    IsTransversal Finset.univ (cuts G) T ↔ (graph T).Connected := by
  constructor
  · exact fun h => Connected.mk fun s t => (reach T s t).mp
      ⟨h.subset_ground,fun A hA => h.hits A ⟨s,t,hA⟩⟩
  · exact fun h => ⟨Finset.subset_univ _,by
      rintro A ⟨s,t,a⟩; exact ((reach T s t).mpr (h s t)).hits A a⟩

def edgeSubset (G H : SimpleGraph V) : Finset G.edgeSet :=
  Finset.univ.filter fun e => e.val ∈ H.edgeSet

lemma graph_eq {H : SimpleGraph V} (sub : H ≤ G) : graph (edgeSubset G H) = H := by
  ext a b
  constructor
  · intro h
    obtain ⟨⟨e,t,eq⟩,_⟩ := h
    exact by rw [← mem_edgeSet,← eq]; exact (Finset.mem_filter.mp t).2
  · intro h
    exact ⟨⟨⟨s(a,b),sub h⟩,Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,h⟩,rfl⟩,h.ne⟩

lemma graph_le (S T : Finset G.edgeSet) : graph S ≤ graph T ↔ S ⊆ T := by
  constructor
  · intro h e he
    exact (edge_iff T e).mp (edgeSet_mono h ((edge_iff S e).mpr he))
  exact fun h => fromEdgeSet_mono (Set.image_mono h)

theorem exercise_2_12_trees (hG : G.Connected) :
    pair {T : Finset G.edgeSet | (graph T).IsTree} (mins (cuts G)) := by
  letI := hG.nonempty
  apply pair_of_blocker
  ext T
  rw [mem_blocker_iff,Set.mem_setOf_eq,isTree_iff_minimal_connected]
  constructor
  · intro h
    refine ⟨(connected T).mp h.1,?_⟩
    intro H hc sub
    have e := graph_eq (sub.trans (subgraph T))
    rw [← e] at hc sub ⊢
    exact (graph_le _ _).mpr (h.2 ((connected _).mpr hc) ((graph_le _ _).mp sub))
  · exact fun h => ⟨(connected T).mpr h.1,fun S hs sub =>
      (graph_le _ _).mp (h.2 ((connected S).mp hs) ((graph_le _ _).mpr sub))⟩

/-- An undirected path edge set is an inclusion-minimal set joining the two terminals. -/
theorem exercise_2_12_paths (G : SimpleGraph V) (s t : V) :
    pair {T : Finset G.edgeSet | Minimal (fun S => (graph S).Reachable s t) T}
      (mins (sepCuts G s t)) := by
  apply pair_of_blocker
  have e : IsTransversal Finset.univ (sepCuts G s t) =
      fun S => (graph S).Reachable s t := funext fun T => propext (reach T s t)
  unfold blocker
  rw [e]

/-- An edge set is a postman deletion when every residual degree is even.
The residual graph may have more than one component. -/
def postman (T : Finset G.edgeSet) : Prop :=
  ∀ v : V, Even (((Finset.univ \ T).filter fun e : G.edgeSet => v ∈ e.val).card)

def oddCuts (G : SimpleGraph V) :=
  {A | ∃ f : V → ZMod 2, Odd (cut G f).card ∧ cut G f = A}

lemma bit {x : ZMod 2} (h : x ≠ 0) : x = 1 := by
  have t : ∀ i : ZMod 2, i = 0 ∨ i = 1 := by decide
  exact (t x).resolve_left h

lemma mass (S : Finset G.edgeSet) (f : V → ZMod 2) :
    ∑ e ∈ S, diff f e = ((S.filter (fun e => diff f e ≠ 0)).card : ZMod 2) := by
  calc
    _ = ∑ e ∈ S, if diff f e ≠ 0 then (1 : ZMod 2) else 0 := by
      apply Finset.sum_congr rfl
      intro e _
      split_ifs with h
      · exact bit h
      · exact not_not.mp h
    _ = _ := by rw [← Finset.sum_filter]; simp

lemma odd_iff (G : SimpleGraph V) (f : V → ZMod 2) :
    Odd (cut G f).card ↔ ∑ e : G.edgeSet, diff f e ≠ 0 := by
  rw [mass,cut,← Nat.not_even_iff_odd,even_iff_two_dvd,ne_eq,ZMod.natCast_eq_zero_iff]

lemma single_diff (v : V) (e : G.edgeSet) :
    diff (Pi.single v (1 : ZMod 2)) e ≠ 0 ↔ v ∈ e.val := by
  rw [diff,ne_eq,sub_eq_zero]
  have ne := (ends e).ne
  conv_rhs => rw [← repr_edge e,Sym2.mem_iff]
  simp only [Pi.single_apply]
  split_ifs <;> simp_all <;> grind

lemma even_all (T : Finset G.edgeSet) :
    postman T ↔ ∀ f : V → ZMod 2, ∑ e ∈ Finset.univ \ T, diff f e = 0 := by
  have single (v : V) :
      Even (((Finset.univ \ T).filter fun e : G.edgeSet => v ∈ e.val).card) ↔
      ∑ e ∈ Finset.univ \ T, diff (Pi.single v (1 : ZMod 2)) e = 0 := by
    rw [even_iff_two_dvd,mass,ZMod.natCast_eq_zero_iff]
    simp only [single_diff]
  constructor
  · intro h f
    calc
      _ = ∑ e ∈ Finset.univ \ T, ∑ v : V, f v * diff (Pi.single v (1 : ZMod 2)) e := by
        apply Finset.sum_congr rfl
        intro e _
        simp [diff,mul_sub,Finset.sum_sub_distrib,Pi.single_apply]
      _ = 0 := by
        rw [Finset.sum_comm]
        exact Finset.sum_eq_zero fun v _ => by rw [← Finset.mul_sum,(single v).mp (h v),mul_zero]
  · exact fun h v => (single v).mpr (h _)

lemma hits_odd {T : Finset G.edgeSet} (h : postman T) :
    IsTransversal Finset.univ (oddCuts G) T := by
  refine ⟨Finset.subset_univ _,?_⟩
  rintro _ ⟨f,o,rfl⟩
  by_contra out
  have zero : ∑ e ∈ T, diff f e = 0 := by
    apply Finset.sum_eq_zero
    intro e he
    by_contra ne
    exact out ⟨e,Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,ne⟩,he⟩⟩
  apply (odd_iff G f).mp o
  rw [← Finset.sum_sdiff (Finset.subset_univ T),zero,add_zero]
  exact (even_all T).mp h f

/-- Each selected edge has a witness odd cut meeting the transversal only
in that edge. Subtracting these cuts over F₂ removes all selected edges. -/
lemma postman_of_minimal {T : Finset G.edgeSet}
    (h : T ∈ blocker Finset.univ (oddCuts G)) : postman T := by
  have wit (i : G.edgeSet) (hi : i ∈ T) :
      ∃ g : V → ZMod 2, (∑ e : G.edgeSet, diff g e) = 1 ∧
        ∀ j ∈ T, diff g j = if j = i then 1 else 0 := by
    obtain ⟨_,⟨g,o,rfl⟩,eq⟩ := Clutter.exercise_2_11 h hi
    refine ⟨g,bit ((odd_iff G g).mp o),?_⟩
    intro j hj
    have iff : diff g j ≠ 0 ↔ j = i := by
      have a := Finset.ext_iff.mp eq j
      simpa [hj,cut] using a
    split_ifs with e
    · exact bit (iff.mpr e)
    · exact not_not.mp (mt iff.mp e)
  choose! g hg using wit
  rw [even_all]
  intro f
  let r := fun a => f a - ∑ i ∈ T, diff f i * g i a
  have formula (e : G.edgeSet) : diff r e = diff f e - ∑ i ∈ T, diff f i * diff (g i) e := by
    simp only [r,diff,mul_sub,Finset.sum_sub_distrib]
    abel
  have vanish (e : G.edgeSet) (he : e ∈ T) : diff r e = 0 := by
    rw [formula,Finset.sum_eq_single_of_mem e he]
    · simp [(hg e he).2 e he]
    · intro j hj ne
      simp [(hg j hj).2 e he,Ne.symm ne]
  have z : ∑ e : G.edgeSet, diff r e = 0 := by
    by_contra ne
    obtain ⟨e,he⟩ := h.1.hits _ ⟨r,(odd_iff G r).mpr ne,rfl⟩
    obtain ⟨a,b⟩ := Finset.mem_inter.mp he
    exact (Finset.mem_filter.mp a).2 (vanish e b)
  simp_rw [formula] at z
  rw [Finset.sum_sub_distrib,Finset.sum_comm (s := Finset.univ) (t := T)] at z
  have e : (∑ i ∈ T, ∑ j : G.edgeSet, diff f i * diff (g i) j) = ∑ i ∈ T, diff f i :=
    Finset.sum_congr rfl fun i hi => by rw [← Finset.mul_sum,(hg i hi).1,mul_one]
  rw [e,← Finset.sum_sdiff (Finset.subset_univ T),add_sub_cancel_right] at z
  exact z

theorem exercise_2_12_postman (G : SimpleGraph V) :
    pair {T : Finset G.edgeSet | Minimal postman T} (mins (oddCuts G)) := by
  apply pair_of_blocker
  ext T
  constructor
  · intro h
    exact ⟨postman_of_minimal h,fun _ h' => h.2 (hits_odd h')⟩
  · intro h
    obtain ⟨S,le,m⟩ := exists_minimal_le_of_wellFoundedLT
      (IsTransversal Finset.univ (oddCuts G)) T (hits_odd h.1)
    exact (Finset.Subset.antisymm le (h.2 (postman_of_minimal m) le)) ▸
      (show S ∈ blocker Finset.univ (oddCuts G) from m)

end SimpleGraph.EdgeBlocking

namespace SimpleGraph.EdgeBlocking

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

lemma incidence_count (S : Finset G.edgeSet) (v : V) :
    (S.filter fun e => v ∈ e.val).card = Nat.card ((graph S).incidenceSet v) := by
  let eq : ↥(S.filter fun e => v ∈ e.val) ≃ (graph S).incidenceSet v := {
    toFun := fun e => ⟨e.1.val,(edge_iff S e.1).mpr (Finset.mem_filter.mp e.2).1,
      (Finset.mem_filter.mp e.2).2⟩
    invFun := fun e => ⟨⟨e.1,edgeSet_mono (subgraph S) e.2.1⟩,
      Finset.mem_filter.mpr ⟨(edge_iff S _).mp e.2.1,e.2.2⟩⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  rw [Nat.card_congr eq.symm,Nat.card_eq_fintype_card,Fintype.card_coe]

def tour (G : SimpleGraph V) := ∃ a : V, ∃ p : G.Walk a a, p.IsEulerian

lemma whole (G : SimpleGraph V) :
    graph (Finset.univ : Finset G.edgeSet) = G := by
  simpa [edgeSubset] using graph_eq (le_refl G)

namespace TwoTriangles
abbrev W := Bool × Fin 3

def joined : SimpleGraph W where
  Adj a b := a ≠ b ∧ (a.1 = b.1 ∨ (a.2 = 0 ∧ b.2 = 0))
  symm := by intro a b; grind
  loopless := by constructor; simp

def apart : SimpleGraph W where
  Adj a b := a ≠ b ∧ a.1 = b.1
  symm := by intro a b; grind
  loopless := by constructor; simp

local instance : DecidableRel joined.Adj := fun a b =>
  inferInstanceAs (Decidable (a ≠ b ∧ (a.1 = b.1 ∨ a.2 = 0 ∧ b.2 = 0)))
local instance : DecidableRel apart.Adj := fun a b =>
  inferInstanceAs (Decidable (a ≠ b ∧ a.1 = b.1))

def bridge : joined.edgeSet := ⟨s((false,0),(true,0)),by
  change joined.Adj _ _; decide⟩

lemma residual : graph (Finset.univ \ ({bridge} : Finset joined.edgeSet)) = apart := by
  ext a b
  have iff : apart.Adj a b ↔ joined.Adj a b ∧ s(a,b) ≠ bridge.1 := by
    simp only [apart,joined,bridge,Sym2.eq_iff]
    rcases a with ⟨_|_,i⟩ <;> rcases b with ⟨_|_,j⟩ <;> simp <;> grind
  rw [iff]
  constructor
  · rintro ⟨⟨e,he,eq⟩,ne⟩
    exact ⟨by rw [← mem_edgeSet,← eq]; exact e.2,
      fun h => (Finset.mem_singleton.not.mp (Finset.mem_sdiff.mp he).2) (Subtype.ext (eq.trans h))⟩
  · rintro ⟨h,ne⟩
    exact ⟨⟨⟨s(a,b),h⟩,Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,
      fun m => ne (congrArg Subtype.val (Finset.mem_singleton.mp m))⟩,rfl⟩,h.ne⟩

lemma separate : ¬ tour apart := by
  rintro ⟨a,p,h⟩
  have same {a b : W} (q : apart.Walk a b) (v : W) (hv : v ∈ q.support) : v.1 = a.1 := by
    induction q with
    | nil => simp at hv; rw [hv]
    | cons ab q ih =>
      rw [Walk.support_cons,List.mem_cons] at hv
      exact hv.elim (fun e => by rw [e]) (fun m => (ih m).trans ab.2.symm)
  have val (b : Bool) : b = a.1 :=
    same p (b,0) (p.fst_mem_support_of_mem_edges (u := (b,1))
      (h.mem_edges_iff.mpr (show apart.Adj (b,0) (b,1) from ⟨by simp,rfl⟩)))
  exact Bool.false_ne_true ((val false).trans (val true).symm)

lemma odd : joined.degree (false,0) = 3 := by decide

lemma connected : joined.Connected := by
  have go (a : W) : joined.Reachable a (false,0) := by
    have h : joined.Reachable a (a.1,0) := by
      by_cases e : a = (a.1,0)
      · rw [← e]
      exact Adj.reachable (show joined.Adj _ _ from ⟨e,Or.inl rfl⟩)
    apply h.trans
    cases a.1
    · exact Reachable.rfl
    · exact Adj.reachable (show joined.Adj _ _ by decide)
  exact Connected.mk fun a b => (go a).trans (go b).symm

/-- With a *single closed walk* as on p. 41, the deletion of the bridge
in two joined triangles is a minimal odd-cut transversal but leaves no tour. -/
theorem exercise_2_12_single_tour_counterexample :
    joined.Connected ∧ ¬ tour joined ∧
    ({bridge} : Finset joined.edgeSet) ∈ blocker Finset.univ (mins (oddCuts joined)) ∧
    ¬ tour (graph (Finset.univ \ ({bridge} : Finset joined.edgeSet))) := by
  have n : ¬ Even (joined.degree (false,0)) := by rw [odd]; decide
  refine ⟨connected,?_,?_,residual ▸ separate⟩
  · rintro ⟨a,p,h⟩
    exact n (h.even_degree_iff.mpr fun ne => (ne rfl).elim)
  suffices m : Minimal postman ({bridge} : Finset joined.edgeSet) by
    have b := (exercise_2_12_postman joined).2.symm ▸ (show ({bridge} : Finset joined.edgeSet) ∈ {S | Minimal postman S} from m)
    convert! b using 2 <;> congr 1 <;> apply Subsingleton.elim
  refine ⟨?_,?_⟩
  · intro v
    have r (I : Fintype joined.edgeSet) :
        graph (@Finset.univ _ I \ ({bridge} : Finset joined.edgeSet)) = apart := by
      convert! residual using 3 <;> congr 1 <;> apply Subsingleton.elim
    rw [incidence_count,r,Nat.card_eq_fintype_card,card_incidenceSet_eq_degree]
    have q : ∀ w : W, apart.degree w = 2 := by decide
    rw [q]; decide
  · intro S post sub
    by_contra bad
    have e : S = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro i hi
      have eq := Finset.mem_singleton.mp (sub hi)
      exact bad (Finset.singleton_subset_iff.mpr (eq ▸ hi))
    subst S
    have d := post (false,0)
    rw [Finset.sdiff_empty,incidence_count,whole,Nat.card_eq_fintype_card,card_incidenceSet_eq_degree] at d
    exact n d

end TwoTriangles
end SimpleGraph.EdgeBlocking

namespace SimpleGraph.EdgeBlocking
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {s t : V}

/-- Two simple paths with the same terminals cannot have properly nested edge sets. -/
lemma paths_antichain {p q : G.Walk s t} (hp : p.IsPath) (hq : q.IsPath)
    (h : q.edgeSet ⊆ p.edgeSet) : p.edgeSet ⊆ q.edgeSet := by
  induction p with
  | nil => simp
  | @cons x y z a p ih =>
    cases q with
    | nil => exact False.elim (by simpa using (Walk.isPath_iff_eq_nil _).mp hp)
    | @cons _ w _ b q =>
      have fst : w = y := by simpa [Walk.snd] using hp.eq_snd_of_mem_edges (w := w) (h (by simp))
      subst w
      have sub : q.edgeSet ⊆ p.edgeSet := by
        intro e he
        have ne : e ≠ s(x,y) := by
          rintro rfl
          have hn := hq.isTrail.edges_nodup
          rw [Walk.edges_cons,List.nodup_cons] at hn
          exact hn.1 he
        have mem : e ∈ (Walk.cons a p).edges := h (by simp [show e ∈ q.edges from he])
        exact (List.mem_cons.mp (by simpa only [Walk.edges_cons] using mem)).resolve_left ne
      have t := ih hp.of_cons hq.of_cons sub
      intro e he
      simp only [Walk.edgeSet,Set.mem_setOf_eq,Walk.edges_cons,List.mem_cons] at he ⊢
      exact he.imp_right fun m => t m

def pathEdges (p : G.Walk s t) : Finset G.edgeSet :=
  Finset.univ.filter fun e => e.val ∈ p.edges

lemma path_reaches (p : G.Walk s t) : (graph (pathEdges p)).Reachable s t := by
  refine ⟨p.transfer _ fun e he => ?_⟩
  exact (edge_iff _ ⟨e,p.edges_subset_edgeSet he⟩).mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _,he⟩)

lemma path_subset (T : Finset G.edgeSet) (h : (graph T).Reachable s t) :
    ∃ p : G.Walk s t, p.IsPath ∧ pathEdges p ⊆ T := by
  obtain ⟨p,hp⟩ := h.exists_isPath
  refine ⟨p.mapLe (subgraph T),(Walk.mapLe_isPath _).mpr hp,?_⟩
  intro e he
  have a := (Finset.mem_filter.mp he).2
  rw [Walk.edges_mapLe_eq_edges] at a
  exact (edge_iff T e).mp (p.edges_subset_edgeSet a)

theorem exercise_2_12_simple_paths (G : SimpleGraph V) (s t : V) :
    pair {T : Finset G.edgeSet | ∃ p : G.Walk s t, p.IsPath ∧ pathEdges p = T}
      (mins (sepCuts G s t)) := by
  have eq : {T : Finset G.edgeSet | ∃ p : G.Walk s t, p.IsPath ∧ pathEdges p = T} =
      {T : Finset G.edgeSet | Minimal (fun S => (graph S).Reachable s t) T} := by
    ext T
    constructor
    · rintro ⟨p,hp,rfl⟩
      refine ⟨path_reaches p,?_⟩
      intro S hs sub
      obtain ⟨q,hq,l⟩ := path_subset S hs
      have inc : q.edgeSet ⊆ p.edgeSet := by
        intro e he
        exact (Finset.mem_filter.mp (sub (l (show (⟨e,q.edges_subset_edgeSet he⟩ : G.edgeSet)
          ∈ pathEdges q from Finset.mem_filter.mpr ⟨Finset.mem_univ _,he⟩)))).2
      intro e he
      exact l (Finset.mem_filter.mpr ⟨Finset.mem_univ _,paths_antichain hp hq inc
        (Finset.mem_filter.mp he).2⟩)
    · intro m
      obtain ⟨p,hp,l⟩ := path_subset T m.1
      exact ⟨p,hp,Finset.Subset.antisymm l (m.2 (path_reaches p) l)⟩
  rw [eq]
  exact exercise_2_12_paths G s t

end SimpleGraph.EdgeBlocking
