/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap07.section_7_5.ch7_sec7_5_theorem_7_26.EquationCall

/-! Bit accounting for a single elimination step. Costs are in the
length of the current equation, input description and query. -/
namespace EllipsoidCut.Grid.Eliminate
open EncodingSize FixedQuery Opaque
open scoped Matrix
variable {n m : ℕ}

def size (h : Chart n) := n+1+rationalVector h.a+rational h.b

lemma a_le (h : Chart n) (j : Fin (n+1)) : rational (h.a j) ≤ size h :=
  (coord_bits _ _).trans ((Nat.le_add_left _ _).trans (Nat.le_add_right _ _))

lemma b_le (h : Chart n) : rational h.b ≤ size h := Nat.le_add_left _ _

def fieldBits (n S Q : ℕ) := 2*(4*(S+(2*(n*S+n*Q)+3)+2)+15+S+2)+3
def extendCost (n S Q : ℕ) :=
  let w := fieldBits n S Q
  Cell.cap w+w+Q+4*(n+1)

lemma extend_le (h : Chart n) (q : Vec n) :
    rationalVector (extend h q).1 ≤ (extend h q).2 ∧
    (extend h q).2 ≤ extendCost n (size h) (rationalVector q) := by
  have hw : Cell.Safe (solveCell h q) (fieldBits n (size h) (rationalVector q)) :=
    ((Cell.read_safe (b_le h)).sub
      (Cell.dot_safe (fun j => Cell.read_safe (a_le h (h.i.succAbove j)))
        (fun j => Cell.read_safe (coord_bits q j)))).div (Cell.read_safe (a_le _ _))
  refine ⟨?_,Nat.add_le_add_right (Nat.add_le_add_right (Frame.put_le hw) _) _⟩
  have he : ∀ i : Fin (n+1), ∀ t : ℚ,
      rationalVector (i.insertNth (α:=fun _ => ℚ) t q) = rational t+rationalVector q := by
    intro i t
    simp only [rationalVector_eq_sum,← Fin.add_sum_removeNth i (fun j =>
      rational ((i.insertNth (α:=fun _ => ℚ) t q) j)),Fin.insertNth_apply_same]
    simp [Fin.removeNth]
  simp only [extend,he,put]
  omega

def adjustBits (S W : ℕ) := 4*(W+(2*((2*(W+S+2)+3)+S)+3)+2)+15
def rowCost (n S W : ℕ) :=
  let z := adjustBits S W
  n*(Cell.cap z+z)+(Cell.cap z+z)+8*(n+1)

lemma row_le (h : Chart n) {g : Vec (n+1)} {b : ℚ} {W : ℕ}
    (hg : rationalVector g+rational b ≤ W) :
    (changeRow h g b).2 ≤ rowCost n (size h) W := by
  have hw (j) := (coord_bits g j).trans ((Nat.le_add_right _ _).trans hg)
  have hb : rational b ≤ W := (Nat.le_add_left _ _).trans hg
  have hs {x y : ℚ} (hx : rational x ≤ W) (hy : rational y ≤ size h) :
      Cell.Safe (adjust h g x y) (adjustBits (size h) W) :=
    (Cell.read_safe hx).sub (((Cell.read_safe (hw h.i)).div
      (Cell.read_safe (a_le h h.i))).mul (Cell.read_safe hy))
  simp only [changeRow,Vector.get_ofFn,rowCost]
  exact Nat.add_le_add_right (Nat.add_le_add
    (Frame.sum_le fun j => Frame.put_le (hs (hw _) (a_le h _))) (Frame.put_le (hs hb (b_le _)))) _

def callCost (π : Polynomial ℕ) (L n S Q : ℕ) :=
  let z := extendCost n S Q
  let w := π.eval (L+z)
  z+w+3+rowCost n S w

lemma call_le (h : Chart n) (p : Source (n+1)) (L : ℕ) (π : Polynomial ℕ)
    (speed : ∀ x, (p.ask x).2 ≤ π.eval (L+rationalVector x)) (q : Vec n) :
    ((compile h p).ask q).2 ≤ callCost π L n (size h) (rationalVector q) := by
  obtain ⟨hx,hc⟩ := extend_le h q
  have hw := (speed _).trans (poly_mono π (Nat.add_le_add_left (hx.trans hc) _))
  simp only [compile,call,callCost]
  cases e : (p.ask (extend h q).1).1
  case cut g b =>
    exact Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add hc hw) _)
      (row_le h ((p.writes _ e).trans hw))
  all_goals exact (Nat.add_le_add_right (Nat.add_le_add hc hw) _).trans (Nat.le_add_right _ _)

def backCost (n S C Q : ℕ) :=
  let z := extendCost n S Q
  z+QueryBits.bound (C+z)+z+(2*(C+z)+3)+2

lemma restore_le (h : Chart n) (c : Vec (n+1)) (y : Vec n) :
    (restore h c y).2 ≤ backCost n (size h) (rationalVector c) (rationalVector y) := by
  obtain ⟨hx,hv⟩ := extend_le h y
  have he := hx.trans hv
  have hw := (QueryBits.dot_cost_le c (extend h y).1).trans
    (QueryBits.bound_mono (Nat.add_le_add_left he _))
  have hs := (QueryBits.dot_size_le c (extend h y).1).trans
    (Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.add_le_add_left he _)) _)
  exact Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hv hw) he) hs) _

section
variable {ι : Type*} {L n S C Q W : ι → ℕ}

lemma extend_rate (hn : Rate L n) (hs : Rate L S) (hq : Rate L Q) :
    Rate L (fun i => extendCost (n i) (S i) (Q i)) := by
  have a := Rate.const L 1
  have b := Rate.const L 2
  have t := Rate.const L 3
  have f := Rate.const L 4
  have dot := (b.mul ((hn.mul hs).add (hn.mul hq))).add t
  have z := (f.mul ((hs.add dot).add b)).add (Rate.const L 15)
  have w := (b.mul ((z.add hs).add b)).add t
  exact ((w.cap.add w).add hq).add (f.mul (hn.add a))

lemma row_rate (hn : Rate L n) (hs : Rate L S) (hw : Rate L W) :
    Rate L (fun i => rowCost (n i) (S i) (W i)) := by
  have a := Rate.const L 1
  have b := Rate.const L 2
  have t := Rate.const L 3
  have y := (b.mul ((hw.add hs).add b)).add t
  have d := (b.mul (y.add hs)).add t
  have z := ((Rate.const L 4).mul ((hw.add d).add b)).add (Rate.const L 15)
  have u := z.cap.add z
  exact ((hn.mul u).add u).add ((Rate.const L 8).mul (hn.add a))

lemma back_rate (hn : Rate L n) (hs : Rate L S) (hc : Rate L C) (hq : Rate L Q) :
    Rate L (fun i => backCost (n i) (S i) (C i) (Q i)) := by
  have z := extend_rate hn hs hq
  have w := hc.add z
  have b := Rate.const L 2
  exact (((z.add w.bits).add z).add ((b.mul w).add (Rate.const L 3))).add b

theorem call_rate (π : Polynomial ℕ) (hn : ∀ i, n i ≤ L i) (hs : Rate L S) :
    Rate (fun i => L i+Q i) (fun i => callCost π (L i) (n i) (S i) (Q i)) := by
  let U := fun i => L i+Q i
  have n' : Rate U n := Rate.small fun i => (hn i).trans (Nat.le_add_right _ _)
  have l : Rate U L := Rate.small fun _ => Nat.le_add_right _ _
  have q : Rate U Q := Rate.small fun _ => Nat.le_add_left _ _
  have s : Rate U S := by
    obtain ⟨p,hp⟩ := hs
    exact ⟨p,fun i => (hp i).trans (poly_mono p (Nat.le_add_right _ _))⟩
  have z := extend_rate n' s q
  have w := (l.add z).eval π
  exact ((z.add w).add (Rate.const U 3)).add (row_rate n' s w)

end
end EllipsoidCut.Grid.Eliminate
