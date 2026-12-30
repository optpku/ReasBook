/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap07.section_7_7.ch7_sec7_7_exercise_7_22.Certificate

/-! Interpretation of the wire graph. The solver only receives an Image;
the definition of a valid answer below has no reference to b, y or the
dynamic program. A label for a missing arc cannot occur in a witness. -/
namespace Mix722.Machine
open ShortestPathLinearProgram
variable {n : ℕ}

noncomputable def Image.network (g : Image n) :
    ShortestPathLinearProgram (Fin (n+2)) (Edge n) :=
  ⟨Prod.fst,fun e => e.2.1,g.source,g.target,fun e => (e.2.2 : ℝ)⟩

def Image.Witness (g : Image n) (wrap : Bool) (w : List (Label n)) : Prop :=
  ∃ l : List (Edge n), w.map g.lookup = l.map some ∧
    (if wrap then g.network.IsCircuit l else g.network.IsStPath l) ∧
      g.network.pathLength l < 0

def Image.Answer (g : Image n) (wrap : Bool) : Option (List (Label n)) → Prop
  | none => ¬ ∃ l, g.Witness wrap l
  | some w => g.Witness wrap w

variable {b : Fin n → ℚ} {y : Fin (n+1) → ℚ} {wrap : Bool} {g : Image n}

lemma preimage (h : Exact b y wrap g) {w : List (Label n)} {l : List (Edge n)}
    (hw : w.map g.lookup = l.map some) :
    ∃ a : List (Arc b), a.map (tag b) = w ∧ a.map (packet b y wrap) = l := by
  induction w generalizing l with
  | nil =>
    simp at hw
    exact ⟨[],rfl,hw.symm⟩
  | cons i w ih =>
    cases l with
    | nil => simp at hw
    | cons e l =>
      obtain ⟨he,hl⟩ := List.cons.inj hw
      obtain ⟨a,ha,he'⟩ := h.2.2.2.2 i e he
      obtain ⟨s,hs,hs'⟩ := ih hl
      exact ⟨a::s,by simp [ha,hs],by simp [he',hs']⟩

lemma walks (g : Image n) (a : List (Arc b)) (u v : Fin (n+2)) :
    g.network.IsDirectedWalkFromTo u v (a.map (packet b y wrap)) ↔
      (graph b y wrap).IsDirectedWalkFromTo u v a := by
  induction a generalizing u with
  | nil => rfl
  | cons e a ih =>
    rw [List.map_cons,IsDirectedWalkFromTo,IsDirectedWalkFromTo,ih]
    rfl

lemma nodes (g : Image n) (a : List (Arc b)) (u : Fin (n+2)) :
    g.network.walkVerticesFrom u (a.map (packet b y wrap)) =
      (graph b y wrap).walkVerticesFrom u a := by
  induction a generalizing u with
  | nil => rfl
  | cons e a ih =>
    rw [List.map_cons,walkVerticesFrom,walkVerticesFrom,ih]
    rfl

lemma faithful (h : Exact b y wrap g) (a : List (Arc b)) :
    ((if wrap then g.network.IsCircuit (a.map (packet b y wrap))
      else g.network.IsStPath (a.map (packet b y wrap))) ∧
      g.network.pathLength (a.map (packet b y wrap)) < 0) ↔ Negative b y wrap a := by
  have hl : g.network.pathLength (a.map (packet b y wrap)) = (graph b y wrap).pathLength a := by
    rw [pathLength,List.map_map]
    rfl
  have hs : g.network.s = (graph b y wrap).s := h.2.1
  have ht : g.network.t = (graph b y wrap).t := h.2.2.1
  simp only [hl,Negative,IsStPath,IsStWalk,ShortestPathLinearProgram.IsCircuit,ne_eq,List.map_eq_nil_iff,walks,nodes,hs,ht]

theorem witness_iff (h : Exact b y wrap g) (w : List (Label n)) :
    g.Witness wrap w ↔ ∃ a, a.map (tag b) = w ∧ Negative b y wrap a := by
  constructor
  · rintro ⟨l,hw,hl⟩
    obtain ⟨a,rfl,rfl⟩ := preimage h hw
    exact ⟨a,rfl,(faithful h a).mp hl⟩
  · rintro ⟨a,rfl,ha⟩
    refine ⟨_,?_,(faithful h a).mpr ha⟩
    simp only [List.map_map]
    exact List.map_congr_left fun i _ => h.2.2.2.1 i

def Violation (b : Fin n → ℚ) (y : Fin (n+1) → ℚ) (wrap : Bool) (s : List (Fin n)) :=
  IsMixingIndexSequence b s ∧ ¬ valid b y wrap s

theorem reduction (h : Exact b y wrap g) :
    (∃ s, Violation b y wrap s) ↔ ∃ w, g.Witness wrap w := by
  rw [show (∃ s, Violation b y wrap s) ↔ _ from separation_iff b y wrap]
  constructor
  · rintro ⟨p,hp⟩
    refine ⟨_,(witness_iff h _).mpr ⟨twoEdges b p,rfl,?_,?_⟩⟩
    · cases wrap
      · exact twoEdges_path b y p
      · exact twoEdges_cycle b y p
    · rw [twoEdges_length]
      exact_mod_cast hp
  · rintro ⟨w,hw⟩
    obtain ⟨a,_,ha⟩ := (witness_iff h w).mp hw
    obtain ⟨p,hp,_⟩ := negative_shape b y wrap ha
    exact ⟨p,hp⟩

end Mix722.Machine
