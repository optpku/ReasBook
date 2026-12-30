/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap07.section_7_5.ch7_sec7_5_example_7_23.Uniform
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap04.section_4_4.ch4_sec4_4_corollary_4_19.Cuts
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap07.incident_edge_finset

namespace Subtour723
open SimpleGraph
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
variable {n m : ℕ} (α : V ≃ Fin n) (β : G.edgeSet ≃ Fin m) (E : Edges n m)

/-- A numbering of vertices and edges. This relation is used in the proof,
never as an input to the algorithm. The endpoints may have either order. -/
def Represents := ∀ e : G.edgeSet,
  s(α.symm (E (β e)).1, α.symm (E (β e)).2) = (e : Sym2 V)

/-- Canonical choice for a mathematical graph without a given orientation. -/
noncomputable def encode : Edges n m := fun i =>
  let e := (β.symm i).1.out
  (α e.1,α e.2)

omit [Fintype V] [DecidableEq V] in
lemma encode_represents : Represents α β (encode α β) := by
  intro e
  simp [encode]
  exact e.1.out_eq

private lemma total_native [DecidableRel G.Adj] (a : Mask m) (z : Fin m → ℝ)
    (S : Finset G.edgeSet) (h : ∀ e, a (β e) ↔ e ∈ S) :
    total a z = S.sum (fun e => z (β e)) := by
  rw [total_eq]
  calc
    _ = ∑ e : G.edgeSet, if e ∈ S then z (β e) else 0 := by
      symm
      exact Fintype.sum_equiv β _ _ (fun e => by simp only [h e])
    _ = _ := by rw [← Finset.sum_filter]; simp

omit [DecidableEq V] in
lemma mem_cross (S : Finset V) (e : G.edgeSet) (u v : V)
    (he : s(u,v) = (e : Sym2 V)) :
    e ∈ δ[G] (S : Set V) ↔ (u ∈ S ∧ v ∉ S) ∨ (v ∈ S ∧ u ∉ S) := by
  rw [mem_cutEdgeFinset_iff]
  constructor
  · rintro ⟨a,ha,b,hb,h⟩
    rw [← he,Sym2.eq_iff] at h
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact .inl ⟨ha,hb⟩
    · exact .inr ⟨ha,hb⟩
  · rintro (⟨hu,hv⟩|⟨hv,hu⟩)
    · exact ⟨u,hu,v,hv,he⟩
    · exact ⟨v,hv,u,hu,Sym2.eq_swap.trans he⟩

lemma total_inc [DecidableRel G.Adj] (h : Represents α β E) (z : Fin m → ℝ) (v : V) :
    total (inc E (α v)) z = (incidentEdgeFinset G v).sum (fun e => z (β e)) := by
  apply total_native
  intro e
  rw [mem_incidentEdgeFinset_iff,← h e,Sym2.mem_iff]
  simp [inc,Equiv.eq_symm_apply]

lemma total_cut [DecidableRel G.Adj] (h : Represents α β E) (z : Fin m → ℝ)
    (c : Side n) (S : Finset V) (hs : ∀ v, v ∈ S ↔ c (α v)) :
    total (cut E c) z = (δ[G] (S : Set V)).sum (fun e => z (β e)) := by
  apply total_native
  intro e
  rw [mem_cross S e _ _ (h e)]
  simp only [cut,decide_eq_true_eq,hs,Equiv.apply_symm_apply]
  grind

omit [DecidableEq V] in
private lemma proper_iff (c : Side n) (S : Finset V) (hs : ∀ v, v ∈ S ↔ c (α v)) :
    Proper (List.finRange n) c ↔ S.Nonempty ∧ S.card < Fintype.card V := by
  have key : S.card < Fintype.card V ↔ ∃ v, v ∉ S := by
    rw [Finset.card_lt_iff_ne_univ,Ne,Finset.eq_univ_iff_forall,not_forall]
  rw [key]
  constructor
  · rintro ⟨i,_,j,_,hne⟩
    have hi := hs (α.symm i)
    have hj := hs (α.symm j)
    simp only [Equiv.apply_symm_apply] at hi hj
    by_cases h : c i
    · exact ⟨⟨_,hi.mpr h⟩,⟨α.symm j,by grind⟩⟩
    · exact ⟨⟨α.symm j,by grind⟩,⟨_,mt hi.mp h⟩⟩
  · rintro ⟨⟨u,hu⟩,v,hv⟩
    exact ⟨α u,by simp,α v,by simp,by have := hs u; have := hs v; grind⟩

theorem native [DecidableRel G.Adj] (h : Represents α β E) (z : Fin m → ℝ) :
    z ∈ poly E ↔
      (∀ e, 0 ≤ z (β e) ∧ z (β e) ≤ 1) ∧
      (∀ v, (incidentEdgeFinset G v).sum (fun e => z (β e)) = 2) ∧
      ∀ S : Finset V, S.Nonempty → S.card < Fintype.card V →
        2 ≤ (δ[G] (S : Set V)).sum (fun e => z (β e)) := by
  constructor
  · rintro ⟨hn,hd,hc⟩
    refine ⟨fun e => hn (β e),fun v => (total_inc α β E h z v).symm.trans (hd _),?_⟩
    intro S hS hlt
    let c : Side n := fun i => decide (α.symm i ∈ S)
    have hs : ∀ v, v ∈ S ↔ c (α v) := by simp [c]
    rw [← total_cut α β E h z c S hs]
    exact hc c ((proper_iff α c S hs).mpr ⟨hS,hlt⟩)
  · rintro ⟨hn,hd,hc⟩
    refine ⟨β.surjective.forall.mpr hn,α.surjective.forall.mpr ?_,?_⟩
    · exact fun v => (total_inc α β E h z v).trans (hd v)
    · intro c hp
      let S := Finset.univ.filter (fun v => c (α v) = true)
      have hs : ∀ v, v ∈ S ↔ c (α v) := by simp [S]
      rw [total_cut α β E h z c S hs]
      exact (proper_iff α c S hs).mp hp |>.elim (hc S)

end Subtour723
