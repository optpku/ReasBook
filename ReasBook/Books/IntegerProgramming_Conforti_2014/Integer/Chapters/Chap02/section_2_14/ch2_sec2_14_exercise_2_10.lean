/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import Mathlib
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap02.section_2_4.ch2_sec2_4_1_definition_2_12.IntersectionGraph
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap02.section_2_4.ch2_sec2_4_2_definition_2_14.CliqueMatrix
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap02.section_2_4.ch2_sec2_4_3_definition_2_15.Clutter

namespace CliqueRows

variable {V : Type*} [Fintype V] [DecidableEq V] (F : Set (Finset V))

def incidence : Matrix F V Bool := fun s v => decide (v ∈ s.val)
def graph := (incidence F).intersectionGraph

omit [Fintype V] in
theorem adj {u v : V} :
    (graph F).Adj u v ↔ u ≠ v ∧ ∃ s ∈ F, u ∈ s ∧ v ∈ s := by
  simp [graph, Matrix.intersectionGraph_adj_iff,incidence]
  grind

def triple : Prop := ∀ a ∈ F, ∀ b ∈ F, ∀ c ∈ F,
    ∃ s ∈ F, (a ∩ b) ∪ (a ∩ c) ∪ (b ∩ c) ⊆ s

def completeRows : Prop := ∀ K : Finset V, (graph F).IsClique (K : Set V) → ∃ s ∈ F, K ⊆ s

theorem criterion : completeRows F ↔
    F.Nonempty ∧ (∀ v : V, ∃ s ∈ F, v ∈ s) ∧ triple F := by
  constructor
  · intro all
    obtain ⟨s,hs,_⟩ := all ∅ (by simp [SimpleGraph.IsClique])
    refine ⟨⟨s,hs⟩,?_,?_⟩
    · intro v
      obtain ⟨t,ht,sub⟩ := all {v} (by simp [SimpleGraph.IsClique])
      exact ⟨t,ht,sub (by simp)⟩
    · intro a ha b hb c hc
      apply all
      intro u hu v hv ne
      apply (adj F).mpr
      refine ⟨ne,?_⟩
      simp only [Finset.mem_coe,Finset.mem_union,Finset.mem_inter] at hu hv
      by_cases h : u ∈ a ∧ v ∈ a
      · exact ⟨a,ha,h⟩
      by_cases k : u ∈ b ∧ v ∈ b
      · exact ⟨b,hb,k⟩
      exact ⟨c,hc,by tauto⟩
  · rintro ⟨⟨s,hs⟩,cover,tr⟩ K
    induction K using Finset.strongInductionOn with
    | _ K ih =>
      intro hK
      by_cases em : K = ∅
      · exact ⟨s,hs,by simp [em]⟩
      obtain ⟨a,ha⟩ := Finset.nonempty_iff_ne_empty.mpr em
      by_cases one : K ⊆ {a}
      · obtain ⟨t,ht,at'⟩ := cover a
        exact ⟨t,ht,one.trans (Finset.singleton_subset_iff.mpr at')⟩
      obtain ⟨b,hb,ba⟩ := Finset.not_subset.mp one
      simp at ba
      by_cases two : K ⊆ {a,b}
      · obtain ⟨t,ht,t₁,t₂⟩ := ((adj F).mp (hK ha hb (Ne.symm ba))).2
        exact ⟨t,ht,two.trans (Finset.insert_subset t₁ (Finset.singleton_subset_iff.mpr t₂))⟩
      obtain ⟨c,hc,cn⟩ := Finset.not_subset.mp two
      simp at cn
      have del (v) (hv : v ∈ K) : ∃ t ∈ F, K.erase v ⊆ t :=
        ih _ (Finset.erase_ssubset hv) (hK.subset (Finset.coe_subset.mpr (Finset.erase_subset _ _)))
      obtain ⟨A,hA,ka⟩ := del a ha
      obtain ⟨B,hB,kb⟩ := del b hb
      obtain ⟨C,hC,kc⟩ := del c hc
      obtain ⟨t,ht,sub⟩ := tr A hA B hB C hC
      refine ⟨t,ht,?_⟩
      intro v hv
      apply sub
      simp only [Finset.mem_union,Finset.mem_inter]
      have va : v ≠ a → v ∈ A := fun h => ka (Finset.mem_erase.mpr ⟨h,hv⟩)
      have vb : v ≠ b → v ∈ B := fun h => kb (Finset.mem_erase.mpr ⟨h,hv⟩)
      have vc : v ≠ c → v ∈ C := fun h => kc (Finset.mem_erase.mpr ⟨h,hv⟩)
      grind

/-- Equality of row supports, hence equality of incidence matrices up to row order.
The nonempty-family clause also handles an empty ground set. -/
theorem exercise_2_10 (h : Clutter.IsClutterOn Finset.univ F) :
    F = ((graph F).maximalCliques : Set (Finset V)) ↔
    F.Nonempty ∧ (∀ v : V, ∃ s ∈ F, v ∈ s) ∧ triple F := by
  classical
  rw [← criterion]
  have row (s) (hs : s ∈ F) : (graph F).IsClique (s : Set V) :=
    fun _ hu _ hv ne => (adj F).mpr ⟨ne,s,hs,hu,hv⟩
  constructor
  · intro e K hK
    obtain ⟨L,sub,hm⟩ := Finite.exists_le_maximal (p := (graph F).IsClique) hK
    refine ⟨L.toFinset,?_,?_⟩
    · rw [e,Finset.mem_coe, SimpleGraph.mem_maximalCliques_iff, Set.coe_toFinset]
      exact hm
    · intro v hv
      exact Set.mem_toFinset.mpr (sub hv)
  · intro all
    ext s
    rw [Finset.mem_coe,SimpleGraph.mem_maximalCliques_iff]
    constructor
    · intro hs
      refine ⟨row s hs,?_⟩
      intro L hL sub
      obtain ⟨t,ht,lt⟩ := all L.toFinset (by simpa using hL)
      have st : s ⊆ t := fun _ hv => lt (Set.mem_toFinset.mpr (sub hv))
      have e : s = t := by_contra fun ne => h.antichain hs ht ne st
      subst t
      exact fun _ hv => lt (Set.mem_toFinset.mpr hv)
    · intro m
      obtain ⟨t,ht,st⟩ := all s m.1
      have ts := m.2 (row _ ht) (Finset.coe_subset.mpr st)
      exact (Finset.Subset.antisymm st (Finset.coe_subset.mp ts)) ▸ ht

theorem exercise_2_10_uncovered :
    ∃ F : Set (Finset (Fin 2)), Clutter.IsClutterOn Finset.univ F ∧ triple F ∧
      F ≠ ((graph F).maximalCliques : Set (Finset (Fin 2))) := by
  let F : Set (Finset (Fin 2)) := {{0}}
  have h : Clutter.IsClutterOn Finset.univ F := by
    refine ⟨fun s _ => Finset.subset_univ _,?_⟩
    intro a ha b hb ne
    simp [F] at ha hb
    exact (ne (ha.trans hb.symm)).elim
  refine ⟨F,h,?_,?_⟩
  · simp [triple,F]
  · intro e
    obtain ⟨s,hs,h1⟩ := ((exercise_2_10 F h).mp e).2.1 1
    simp [F] at hs
    simp [hs] at h1

end CliqueRows
