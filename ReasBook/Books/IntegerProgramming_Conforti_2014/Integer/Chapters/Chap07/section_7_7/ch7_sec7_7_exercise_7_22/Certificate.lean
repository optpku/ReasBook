/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap07.section_7_7.ch7_sec7_7_exercise_7_22.Output

/-! Shape of *any* returned simple path or circuit, including a circuit
whose first arc is a return arc. There is no optimality requirement
on a negative certificate. -/
namespace Mix722.Machine
open ShortestPathLinearProgram
variable {n : ℕ} (b : Fin n → ℚ) (y : Fin (n+1) → ℚ) (wrap : Bool)

lemma not_sink (i : Fin n) : i.succ.succ ≠ (1 : Fin (n+2)) := by
  change _ ≠ (0 : Fin (n+1)).succ
  exact fun h => Fin.succ_ne_zero _ (Fin.succ_injective _ h)

@[local simp] lemma zero_ne_index (i : Fin n) : (0 : Fin (n+2)) ≠ i.succ.succ :=
  Ne.symm (Fin.succ_ne_zero _)

lemma path_shape {l : List (Arc b)} (h : (graph b y false).IsStPath l) :
    ∃ p, l = twoEdges b p := by
  have hw := h.1
  rcases l with _|⟨a,_|⟨c,_|⟨d,l⟩⟩⟩
  · simp [IsStWalk,IsDirectedWalkFromTo,graph] at hw
  · cases a <;> simp [IsStWalk,IsDirectedWalkFromTo,graph,source,target,not_sink] at hw
  · cases a <;> cases c <;>
      simp [IsStWalk,IsDirectedWalkFromTo,graph,source,target] at hw
    next i p =>
      refine ⟨p,?_⟩
      have hi : i = ⟨p.val.1,p.property.1⟩ := Subtype.ext hw.symm
      rw [hi]
      rfl
  · cases a <;> cases c <;> cases d <;>
      simp [IsStWalk,IsDirectedWalkFromTo,graph,source,target,not_sink] at hw

lemma cycle_shape {l : List (Arc b)} (h : (graph b y true).IsCircuit l) :
    ∃ p, l = twoEdges b p ∨ l = (twoEdges b p).reverse := by
  obtain ⟨hne,w,hw,hd⟩ := h
  rcases l with _|⟨a,_|⟨c,_|⟨d,l⟩⟩⟩
  · contradiction
  · rw [IsDirectedWalkFromTo,IsDirectedWalkFromTo] at hw
    obtain ⟨rfl,he⟩ := hw
    cases a <;> simp [graph,source,target] at he
  · rw [IsDirectedWalkFromTo,IsDirectedWalkFromTo,IsDirectedWalkFromTo] at hw
    obtain ⟨rfl,hc,he⟩ := hw
    cases a <;> cases c <;> simp [graph,source,target] at hc he
    · next i p =>
        refine ⟨p,Or.inl ?_⟩
        have hi : i = ⟨p.val.1,p.property.1⟩ := Subtype.ext hc.symm
        rw [hi]
        rfl
    · next p i =>
        refine ⟨p,Or.inr ?_⟩
        have hi : i = ⟨p.val.1,p.property.1⟩ := Subtype.ext he
        rw [hi]
        rfl
  · rw [IsDirectedWalkFromTo,IsDirectedWalkFromTo,IsDirectedWalkFromTo] at hw
    obtain ⟨rfl,hc,hd',he⟩ := hw
    cases a <;> cases c <;> cases d <;> simp [graph,source,target] at hc hd'
    · cases l with
      | nil => simp [IsDirectedWalkFromTo,graph,source,target] at he
      | cons e l =>
        cases e
        · simp [IsDirectedWalkFromTo,graph,source,target] at he
        · cases l <;> simp [walkVerticesFrom,graph,target] at hd
    · cases l <;> simp [walkVerticesFrom,graph,target] at hd

def Negative (l : List (Arc b)) : Prop :=
  (if wrap then (graph b y wrap).IsCircuit l else (graph b y wrap).IsStPath l) ∧
    (graph b y wrap).pathLength l < 0

lemma negative_shape {l : List (Arc b)} (h : Negative b y wrap l) :
    ∃ p, score b y wrap p < 0 ∧ (l = twoEdges b p ∨ l = (twoEdges b p).reverse) := by
  obtain ⟨hw,hl⟩ := h
  have hs : ∃ p, l = twoEdges b p ∨ l = (twoEdges b p).reverse := by
    cases wrap
    · obtain ⟨p,hp⟩ := path_shape b y hw
      exact ⟨p,Or.inl hp⟩
    · exact cycle_shape b y hw
  obtain ⟨p,hp⟩ := hs
  refine ⟨p,?_,hp⟩
  have he : (graph b y wrap).pathLength l = (score b y wrap p : ℝ) := by
    rcases hp with rfl|rfl
    · exact twoEdges_length b y wrap p
    · rw [← twoEdges_length]
      simp [pathLength]
  rw [he] at hl
  exact_mod_cast hl

lemma negative_length {l : List (Arc b)} (h : Negative b y wrap l) : l.length = 2 := by
  obtain ⟨p,_,hp⟩ := negative_shape b y wrap h
  rcases hp with rfl|rfl <;> simp [twoEdges]

end Mix722.Machine
