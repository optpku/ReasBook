/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap07.section_7_5.ch7_sec7_5_theorem_7_26.Translation

/-! Pay for translation inside each polar query, then lift the separating
inequality back to the original coordinates. -/
namespace EllipsoidCut.Grid.Frame
open EncodingSize FixedQuery
open scoped Matrix
variable {n : ℕ}

def callCost (n C Q U : ℕ) :=
  let Y := moveCost n U C
  U+Y+QueryBits.bound (Q+Y)+
    (QueryBits.bound (rational 1+(2*(Q+Y)+3))+2+Y+rational 1)

lemma call_le (p : Plan n) {q c : Vec n} {U C : ℕ} (hc : rationalVector c ≤ C)
    (hu : (p.run q).2 ≤ U) :
    ((call c p).run q).2 ≤ callCost n C (rationalVector q) U := by
  simp only [call,polarCall,polarPost,callCost]
  cases e : (p.run q).1.1 with
  | vertex x =>
    have hx := (Nat.le_add_right _ _).trans ((vertex_size_le p q x e).trans hu)
    obtain ⟨h1,h2⟩ := move_le hx hc
    have hy := h1.trans h2
    have hq := Nat.add_le_add_left hy (rationalVector q)
    have hd := (QueryBits.dot_cost_le q (move x c).1).trans (QueryBits.bound_mono hq)
    have hw := (QueryBits.dot_size_le q (move x c).1).trans
      (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hq) 3)
    have ht := (QueryBits.lt_cost_le 1 (QueryBits.dot q (move x c).1).1).trans
      (QueryBits.bound_mono (Nat.add_le_add_left hw (rational 1)))
    dsimp only
    split <;> dsimp only <;> omega
  | _ => dsimp only; omega

lemma call_uniform {ι : Type*} {len dim : ι → ℕ} (c : ∀ i, Vec (dim i))
    (p : ∀ i, Plan (dim i)) (hd : ∀ i, dim i ≤ len i)
    (ρ π : Polynomial ℕ) (hc : ∀ i, rationalVector (c i) ≤ ρ.eval (len i))
    (hu : ∀ i q, ((p i).run q).2 ≤ π.eval (len i+rationalVector q)) :
    ∃ σ : Polynomial ℕ, ∀ i q,
      ((call (c i) (p i)).run q).2 ≤ σ.eval (len i+rationalVector q) := by
  let I := Σ i, Vec (dim i)
  let S := fun z : I => len z.1+rationalVector z.2
  have hn : Rate S (fun z => dim z.1) := Rate.small fun z => (hd z.1).trans (Nat.le_add_right _ _)
  have hl : Rate S (fun z => len z.1) := Rate.small fun _ => Nat.le_add_right _ _
  have hq : Rate S (fun z => rationalVector z.2) := Rate.small fun _ => Nat.le_add_left _ _
  have hs : Rate S S := Rate.small fun _ => le_rfl
  have u := hs.eval π
  have y := move_rate hn u (hl.eval ρ)
  have t := Rate.const S (rational 1)
  have a := Rate.const S 2
  have b := hq.add y
  have r := (((t.add ((a.mul b).add (Rate.const S 3))).bits.add a).add y).add t
  obtain ⟨σ,hσ⟩ := ((u.add y).add b.bits).add r
  exact ⟨σ,fun i q => (call_le _ (hc i) (hu i q)).trans (hσ ⟨i,q⟩)⟩

def liftRhs (c x : Vec n) :=
  (Cell.read 1).add (Cell.dot (fun j => Cell.read (x j)) (fun j => Cell.read (c j)))

def finish (c x : Vec n) (v : ℚ) : Action n × ℕ :=
  let t := QueryBits.lt 1 v
  if t.1 then
    let b := liftRhs c x
    (.cut x b.val,t.2+2+rationalVector x+put b)
  else (.inside,t.2+2)

lemma finish_ok {P : Set (V n)} {q c x : Vec n}
    (hp : is_polyhedron (shifted P c)) (hz : (0 : V n) ∈ shifted P c)
    (ho : Optimizes (dual (shifted P c)) (q-c) (.vertex x)) :
    Separates P q (finish c x ((q-c) ⬝ᵥ x)).1 := by
  have hs := post_dual (q-c) x ho
  rw [bidual _ hp hz] at hs
  simp only [finish,polarPost] at hs ⊢
  split at hs <;> rename_i ht
  · rw [if_pos ht]
    change Separates _ _ (.cut _ _) at hs
    obtain ⟨a,b⟩ := hs
    simp only [liftRhs,Cell.add_val,Cell.dot_val,Cell.read,Separates,Rat.cast_add,cast_dot,
      Rat.cast_one]
    constructor
    · intro z hz
      have hu := a (z-realVec c) (by simpa [shifted] using hz)
      rwa [dotProduct_sub,Rat.cast_one,sub_le_iff_le_add] at hu
    · rwa [cast_sub,dotProduct_sub,Rat.cast_one,lt_sub_iff_add_lt] at b
  · rw [if_neg ht]
    change realVec (q-c)+realVec c ∈ P at hs
    change realVec q ∈ P
    simpa [cast_sub] using hs

def finishCost (n C U : ℕ) :=
  let w := 4*(rational 1+(2*(n*U+n*C)+3))+15
  QueryBits.bound (rational 1+U)+2+U+(Cell.cap w+w)

lemma finish_le {c x : Vec n} {v : ℚ} {C U : ℕ} (hc : rationalVector c ≤ C)
    (hu : rationalVector x+rational v ≤ U) : (finish c x v).2 ≤ finishCost n C U := by
  have hx : rationalVector x ≤ U := by omega
  have ht := (QueryBits.lt_cost_le 1 v).trans (QueryBits.bound_mono
    (Nat.add_le_add_left (show rational v ≤ U by omega) (rational 1)))
  have hw := put_le ((Cell.read_safe (x:=1) le_rfl).add (Cell.dot_safe
    (fun j => Cell.read_safe ((coord_bits _ j).trans hx))
    (fun j => Cell.read_safe ((coord_bits _ j).trans hc))))
  simp only [finish,finishCost]
  split
  · exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_right ht _) hx) hw
  · dsimp only; omega

def separate (r t : Parameters) (L : ℕ) (p : Plan n) (q : Vec n) :=
  let z := find r L p
  let a := move q z.1
  let u := Callback.convertPlan t L (call z.1 p) a.1
  match u.1 with
  | some (x,v) =>
    let b := finish z.1 x v
    (b.1,z.2+a.2+u.2+b.2)
  | none => (.inside,z.2+a.2+u.2+1)

end EllipsoidCut.Grid.Frame
