/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap07.section_7_5.ch7_sec7_5_theorem_7_26.Callback

/-! Translate a bounded body by its computed interior point. Only the proof
of well-describedness sees a matrix. Query execution uses vector subtraction. -/
namespace EllipsoidCut.Grid.Frame
open EncodingSize FixedQuery
open scoped Matrix
variable {n : ℕ}

def shifted (P : Set (V n)) (c : Vec n) := {z : V n | z+realVec c ∈ P}

lemma shifted_interior {P : Set (V n)} {c : Vec n} (h : realVec c ∈ interior P) :
    (0:V n) ∈ interior (shifted P c) := by
  have hs : (fun z => z+realVec c) ⁻¹' (interior P) ⊆ shifted P c :=
    fun z hx => (show z+realVec c ∈ P from interior_subset hx)
  exact interior_maximal hs (isOpen_interior.preimage (by fun_prop)) (by simpa using h)

lemma shifted_compact {P : Set (V n)} (c : Vec n) (h : IsCompact P) :
    IsCompact (shifted P c) := by
  have eq : shifted P c = (fun z => z-realVec c) '' P := by
    ext x
    constructor
    · exact fun hx => ⟨x+realVec c,hx,add_sub_cancel_right _ _⟩
    · rintro ⟨y,hy,rfl⟩
      simpa [shifted] using hy
  rw [eq]
  exact h.image (by fun_prop)

lemma shifted_family {ι : Type*} {len dim : ι → ℕ} {P : ∀ i, Set (V (dim i))}
    (h : IsWellDescribedFamily len dim P) (c : ∀ i, Vec (dim i)) (ρ : Polynomial ℕ)
    (hc : ∀ i, rationalVector (c i) ≤ ρ.eval (len i)) :
    IsWellDescribedFamily len dim (fun i => shifted (P i) (c i)) := by
  obtain ⟨π,hπ⟩ := (isWellDescribedFamily_iff len dim P).mp h
  have hl : Rate len len := Rate.small fun _ => le_rfl
  have hn : Rate len dim := Rate.small fun i => (hπ i).1
  have ha := hl.eval π
  have hw := (Rate.const len 2).mul ((hn.mul ha).add (hl.eval ρ))
  have hb := ((Rate.const len 4).mul ((ha.add (hw.add (Rate.const len 3))).add
    (Rate.const len 2))).add (Rate.const len 15)
  obtain ⟨p,hp⟩ := ha.add hb
  refine (isWellDescribedFamily_iff _ _ _).mpr ⟨p,fun i => ?_⟩
  obtain ⟨hd,m,A,b,e,hw,hv⟩ := hπ i
  refine ⟨hd,m,A,fun j => b j-A j ⬝ᵥ c i,?_,fun j l =>
    ((hw j l).trans (Nat.le_add_right _ _)).trans (hp i),fun j => ?_⟩
  · ext x
    simp only [shifted,Set.mem_setOf_eq,e,mem_rational_matrix_polyhedron]
    apply forall_congr'
    intro j
    change realVec (A j) ⬝ᵥ (x+realVec (c i)) ≤ (b j:ℝ) ↔
      realVec (A j) ⬝ᵥ x ≤ ((b j-A j ⬝ᵥ c i : ℚ):ℝ)
    rw [dotProduct_add,Rat.cast_sub,cast_dot,le_sub_iff_add_le]
  · have hd := (QueryBits.dot_size_le (A j) (c i)).trans
      (Nat.add_le_add_right (Nat.mul_le_mul_left 2 (Nat.add_le_add (vec_le (hw j)) (hc i))) 3)
    rw [QueryBits.dot_eq] at hd
    have hr := ((Cell.read_safe (hv j)).sub (Cell.read_safe hd)).1
    simp only [Cell.sub_val,Cell.read] at hr
    exact (hr.trans (Nat.le_add_left _ _)).trans (hp i)

def move (x c : Vec n) : Vec n × ℕ :=
  let v := Vector.ofFn (diff x c)
  (fun i => (v.get i).val,∑ i, put (v.get i))

lemma move_val (x c : Vec n) : (move x c).1 = x-c := by
  funext i
  simp [move,diff,Cell.read]

def moveCost (n X C : ℕ) :=
  let a := 4*(X+C+2)+15
  n*(Cell.cap a+a)

lemma move_le {X C : ℕ} {x c : Vec n} (hx : rationalVector x ≤ X)
    (hc : rationalVector c ≤ C) :
    rationalVector (move x c).1 ≤ (move x c).2 ∧ (move x c).2 ≤ moveCost n X C := by
  simp only [move,Vector.get_ofFn,rationalVector_eq_sum]
  exact ⟨Finset.sum_le_sum fun _ _ => Nat.le_add_left _ _,sum_le fun j => put_le
    ((Cell.read_safe ((coord_bits _ j).trans hx)).sub (Cell.read_safe ((coord_bits _ j).trans hc)))⟩

lemma move_rate {ι : Type*} {S d X C : ι → ℕ} (hn : Rate S d)
    (hx : Rate S X) (hc : Rate S C) :
    Rate S (fun i => moveCost (d i) (X i) (C i)) := by
  have w := ((Rate.const S 4).mul ((hx.add hc).add (Rate.const S 2))).add (Rate.const S 15)
  exact hn.mul (w.cap.add w)

lemma shifted_opt {P : Set (V n)} {q x : Vec n} (c : Vec n) (h : Optimizes P q (.vertex x)) :
    Optimizes (shifted P c) q (.vertex (x-c)) := by
  refine ⟨by simpa [shifted,cast_sub] using h.1,fun z hz => ?_⟩
  rw [cast_sub,dotProduct_sub,le_sub_iff_add_le,← dotProduct_add]
  exact h.2 _ hz

def polarCall (c : Vec n) (p : Plan n) (q : Vec n) :=
  let r := p.run q
  match r.1.1 with
  | .vertex x =>
    let y := move x c
    let d := QueryBits.dot q y.1
    let a := polarPost (.vertex y.1,d.1)
    (a.1,r.2+y.2+d.2+a.2)
  | _ => (.inside,r.2+1)

def call (c : Vec n) (p : Plan n) : Callback.Code n where
  run := polarCall c p
  written := by
    intro q a b e
    simp only [polarCall,polarPost] at e ⊢
    cases h : (p.run q).1.1 <;> rw [h] at e <;> try contradiction
    dsimp only at e ⊢
    split at e
    · rename_i ht
      rw [if_pos ht]
      cases e
      dsimp only
      omega
    · contradiction

lemma call_ok {P : Set (V n)} (h : IsCompact P) (hne : P.Nonempty)
    (s : LinearOptimizationSolver P) (c q : Vec n) :
    Separates (dual (shifted P c)) q (Callback.oracle (call c s.program) q) := by
  have ha := (attainingOptimizer h hne s).correct q
  change Attains _ _ (s.program.eval q) at ha
  simp only [Callback.oracle,call,polarCall,Plan.run_correct,move_val,QueryBits.dot_eq]
  cases e : s.program.eval q <;> rw [e] at ha
  case vertex x => exact post_dual q _ (shifted_opt c (x:=x) (e ▸ s.correct q))
  all_goals contradiction

end EllipsoidCut.Grid.Frame
