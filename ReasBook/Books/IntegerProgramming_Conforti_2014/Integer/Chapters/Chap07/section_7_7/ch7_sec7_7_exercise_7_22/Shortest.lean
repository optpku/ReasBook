/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap07.section_7_7.ch7_sec7_7_exercise_7_22.Uniform

/-! Adapter for an ordinary shortest-path solver. The solver returns
arc names only, or reports that the sink is unreachable. We read and
sum the two weights ourselves, even when the minimum is nonnegative. -/
namespace Mix722.Machine
open ShortestPathLinearProgram EncodingSize EllipsoidCut.Grid
variable {n : ℕ} {b : Fin n → ℚ} {y : Fin (n+1) → ℚ} {g : Image n}

def Image.Path (g : Image n) (w : List (Label n)) (c : ℝ) :=
  ∃ l : List (Edge n), w.map g.lookup = l.map some ∧ g.network.IsStPath l ∧
    g.network.pathLength l = c

def Image.Shortest (g : Image n) : Option (List (Label n)) → Prop
  | none => ¬ ∃ w c, g.Path w c
  | some w => ∃ c, g.Path w c ∧ ∀ v d, g.Path v d → c ≤ d

lemma path_witness (w : List (Label n)) :
    g.Witness false w ↔ ∃ c, g.Path w c ∧ c < 0 := by
  constructor
  · rintro ⟨l,h,e,hc⟩
    exact ⟨_,⟨l,h,e,rfl⟩,hc⟩
  · rintro ⟨_,⟨l,h,e,rfl⟩,hc⟩
    exact ⟨l,h,e,hc⟩

lemma pair_cost (hg : Exact b y false g) {w : List (Label n)} {c : ℝ}
    (h : g.Path w c) :
    ∃ i j u v, w = [i,j] ∧ g.lookup i = some u ∧ g.lookup j = some v ∧
      c = ((u.2.2 + v.2.2 : ℚ) : ℝ) := by
  obtain ⟨l,h,e,rfl⟩ := h
  obtain ⟨a,rfl,rfl⟩ := preimage hg h
  have hs : g.network.s = (graph b y false).s := hg.2.1
  have ht : g.network.t = (graph b y false).t := hg.2.2.1
  simp only [IsStPath,IsStWalk,walks,nodes,hs,ht] at e
  obtain ⟨p,rfl⟩ := path_shape b y e
  refine ⟨_,_,_,_,rfl,hg.2.2.2.1 _,hg.2.2.2.1 _,?_⟩
  simp [pathLength,twoEdges,Image.network]

def signCheck (g : Image n) : List (Label n) → Bool × ℕ
  | [i,j] =>
    match g.lookup i, g.lookup j with
    | some u, some v => below ((Cell.read u.2.2).add (Cell.read v.2.2)) (Cell.read 0)
    | _,_ => (false,1)
  | _ => (false,1)

lemma sign_correct (hg : Exact b y false g) {w : List (Label n)} {c : ℝ}
    (h : g.Path w c) : (signCheck g w).1 = true ↔ c < 0 := by
  obtain ⟨i,j,u,v,rfl,hu,hv,rfl⟩ := pair_cost hg h
  simp [signCheck,hu,hv,Cell.read]
  norm_cast

def addWidth (L : ℕ) := 4*(wide L+wide L)+15
def signWork (L : ℕ) :=
  Cell.cap (addWidth L) + Cell.cap (addWidth L) +
    QueryBits.bound (addWidth L + addWidth L) + 1

lemma sign_bound (hg : Exact b y false g) (w : List (Label n)) :
    (signCheck g w).2 ≤ signWork (size b y) := by
  have small (l e) (he : g.lookup l = some e) :
      (Cell.read e.2.2).Safe (wide (size b y)) := by
    obtain ⟨a,_,rfl⟩ := hg.2.2.2.2 _ _ he
    exact Cell.read_safe (weight_width _ _ _ _)
  unfold signCheck
  split
  · split
    next _ _ u v hu hv =>
      have ha := (small _ u hu).add (small _ v hv)
      have hz : (Cell.read 0).Safe (addWidth (size b y)) :=
        Cell.read_safe ((show rational 0 ≤ 2 by decide).trans (by unfold addWidth; omega))
      exact (Nat.add_le_add (Nat.add_le_add ha.2 hz.2) ((QueryBits.lt_cost_le _ _).trans
        (QueryBits.bound_mono (Nat.add_le_add ha.1 hz.1)))).trans (Nat.le_add_right _ 1)
    · exact Nat.le_add_left 1 _
  · exact Nat.le_add_left 1 _

/-- A shortest path with weight zero is not a violation. -/
def convert (p : Prepared n) (wrap : Bool) (r : Option (List (Label n))) :
    Option (List (Label n)) × ℕ :=
  if wrap then (r,1) else
    match r with
    | none => (none,1)
    | some w =>
      let d := signCheck p.image w
      (if d.1 then r else none,1+replyBits p.bits+2*scan p.bits+d.2)

def SolverReply (g : Image n) (wrap : Bool) (r : Option (List (Label n))) :=
  if wrap then g.Answer true r else g.Shortest r

lemma convert_ok {p : Prepared n} {wrap : Bool} (hg : Exact b y wrap p.image)
    {r : Option (List (Label n))} (hr : SolverReply p.image wrap r) :
    p.image.Answer wrap (convert p wrap r).1 := by
  cases wrap
  · cases r with
    | none =>
      change ¬ ∃ w c, p.image.Path w c at hr
      rintro ⟨w,hw⟩
      obtain ⟨c,hc,_⟩ := (path_witness _).mp hw
      exact hr ⟨w,c,hc⟩
    | some w =>
      change ∃ c, p.image.Path w c ∧ ∀ v d, p.image.Path v d → c ≤ d at hr
      obtain ⟨c,hc,hm⟩ := hr
      simp only [convert,Bool.false_eq_true,if_false]
      split
      next h => exact (path_witness _).mpr ⟨c,hc,(sign_correct hg hc).mp h⟩
      next h =>
        rintro ⟨v,hv⟩
        obtain ⟨d,hd,hneg⟩ := (path_witness _).mp hv
        exact h ((sign_correct hg hc).mpr ((hm v d hd).trans_lt hneg))
  · exact hr

end Mix722.Machine
