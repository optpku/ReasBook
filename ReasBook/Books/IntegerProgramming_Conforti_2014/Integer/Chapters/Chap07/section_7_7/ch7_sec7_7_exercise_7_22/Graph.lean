/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap04.section_4_3_2.ch4_sec4_3_2_remark_4_12
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap07.section_7_7.ch7_sec7_7_exercise_7_22.Routes

namespace ShortestPathLinearProgram

variable {V : Type _} {A : Type _}

/-- A shortest-path instance has a negative `s,t` path when some directed `s,t` path has negative
total length. This is the decision form solved by computing a shortest `s,t` path. -/
def HasNegativeStPath (P : ShortestPathLinearProgram V A) : Prop :=
  ∃ p : List A, P.IsStPath p ∧ P.pathLength p < 0

end ShortestPathLinearProgram

namespace Mix722
open ShortestPathLinearProgram
variable {n : ℕ} (b : Fin n → ℚ) (y : Fin (n+1) → ℚ) (wrap : Bool)

abbrev Start := {i : Fin n // 0 < f b i}
abbrev Pair := {p : Fin n × Fin n // 0 < f b p.1 ∧ Endpoints b p.1 p.2}
abbrev Arc := Sum (Start b) (Pair b)

theorem arc_bound : Fintype.card (Arc b) ≤ n + n*n := by
  rw [Fintype.card_sum]
  simpa using Nat.add_le_add
    (Fintype.card_subtype_le (fun i : Fin n => 0 < f b i))
    (Fintype.card_subtype_le (fun p : Fin n × Fin n => 0 < f b p.1 ∧ Endpoints b p.1 p.2))

def entry (i : Fin n) := y 0 + f b i * z b y i
def finish (i j : Fin n) (s : List (Fin n)) :=
  cost b y i s - f b j + (if wrap then (1 - f b j) * z b y i else 0)
def score (p : Pair b) :=
  entry b y p.val.1 + finish b y wrap p.val.1 p.val.2 (routes b y n p.val.1 p.val.2)

def source : Arc b → Fin (n+2)
  | .inl _ => 0
  | .inr p => p.val.1.succ.succ

def target : Arc b → Fin (n+2)
  | .inl i => i.val.succ.succ
  | .inr _ => if wrap then 0 else 1

def weight : Arc b → ℚ
  | .inl i => entry b y i.val
  | .inr p => finish b y wrap p.val.1 p.val.2 (routes b y n p.val.1 p.val.2)

noncomputable def graph : ShortestPathLinearProgram (Fin (n+2)) (Arc b) :=
  ⟨source b, target b wrap, 0, if wrap then 0 else 1, fun a => (weight b y wrap a : ℝ)⟩

def twoEdges (p : Pair b) : List (Arc b) :=
  [.inl ⟨p.val.1,p.property.1⟩, .inr p]

theorem twoEdges_length (p : Pair b) :
    (graph b y wrap).pathLength (twoEdges b p) = (score b y wrap p : ℝ) := by
  simp [pathLength,graph,twoEdges,weight,score]

theorem twoEdges_path (p : Pair b) : (graph b y false).IsStPath (twoEdges b p) := by
  have a : (0 : Fin (n+2)) ≠ p.val.1.succ.succ := Ne.symm (Fin.succ_ne_zero _)
  have c : p.val.1.succ.succ ≠ (1 : Fin (n+2)) := by
    change _ ≠ (0 : Fin (n+1)).succ
    exact fun h => Fin.succ_ne_zero _ (Fin.succ_injective _ h)
  simp [IsStPath, IsStWalk, IsDirectedWalkFromTo, graph, source, target, twoEdges,
    walkVerticesFrom, a, c]

theorem twoEdges_cycle (p : Pair b) : (graph b y true).IsCircuit (twoEdges b p) := by
  refine ⟨by simp [twoEdges], 0, ?_⟩
  simp [IsDirectedWalkFromTo, graph, source, target, twoEdges, walkVerticesFrom]

private def potential : Fin (n+2) → ℚ :=
  Fin.cases 0 (Fin.cases 0 (entry b y))

private theorem no_negative_walk (h : ∀ p : Pair b, 0 ≤ score b y wrap p)
    {u v : Fin (n+2)} {l : List (Arc b)}
    (hw : (graph b y wrap).IsDirectedWalkFromTo u v l) :
    (potential b y v : ℝ) ≤ potential b y u + (graph b y wrap).pathLength l := by
  induction l generalizing u with
  | nil =>
    rw [IsDirectedWalkFromTo] at hw
    simp [hw,pathLength]
  | cons a l ih =>
    rw [IsDirectedWalkFromTo] at hw
    obtain ⟨rfl,ht⟩ := hw
    have ha : potential b y (target b wrap a) ≤ potential b y (source b a) + weight b y wrap a := by
      cases a with
      | inl i => simp [potential, target,source,weight]
      | inr p =>
        have aux : potential b y (if wrap then 0 else 1) = 0 := by cases wrap <;> rfl
        have hp := h p
        rw [target,aux,source,weight]
        simpa [score,potential] using hp
    have hr : (potential b y ((graph b y wrap).head a) : ℝ) ≤
        potential b y ((graph b y wrap).tail a) + (graph b y wrap).length a := by
      change (potential b y (target b wrap a) : ℝ) ≤ (potential b y (source b a) : ℝ) + (weight b y wrap a : ℝ)
      exact_mod_cast ha
    apply (ih ht).trans
    simp only [pathLength, List.map_cons, List.sum_cons, ← add_assoc]
    exact add_le_add_left hr _

theorem shortest_iff :
    (graph b y false).HasNegativeStPath ↔ ∃ p : Pair b, score b y false p < 0 := by
  constructor
  · rintro ⟨l,hl,hn⟩
    by_contra! h
    have H := no_negative_walk b y false h hl.1
    have ht : potential b y ((graph b y false).t) = 0 := rfl
    have hs : potential b y ((graph b y false).s) = 0 := rfl
    rw [ht,hs,Rat.cast_zero,zero_add] at H
    exact hn.not_ge H
  · rintro ⟨p,hp⟩
    exact ⟨_,twoEdges_path b y p, by rw [twoEdges_length]; exact_mod_cast hp⟩

theorem circuit_iff :
    (graph b y true).HasNegativeLengthCircuit ↔ ∃ p : Pair b, score b y true p < 0 := by
  constructor
  · rintro ⟨l,⟨_,v,hl,_⟩,hn⟩
    by_contra! h
    have H := no_negative_walk b y true h hl
    linarith
  · rintro ⟨p,hp⟩
    exact ⟨_,twoEdges_cycle b y p, by rw [twoEdges_length]; exact_mod_cast hp⟩

end Mix722
