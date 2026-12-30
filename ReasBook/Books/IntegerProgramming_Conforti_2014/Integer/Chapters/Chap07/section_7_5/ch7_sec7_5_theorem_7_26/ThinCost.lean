/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap07.section_7_5.ch7_sec7_5_theorem_7_26.ThinEquation

/-! Evaluate the squared width and recover a level with all arithmetic
and continued-fraction costs included. -/
namespace EllipsoidCut.Grid.Reduce
open EncodingSize FixedQuery
open scoped Matrix
variable {n m k : ℕ}

def gapBits (H : ℕ) := 2*(3+(2*H+2+1+2)+2)+3
def radiusBits (H : ℕ) := 2*(gapBits H+gapBits H)+3
def leftBits (n s H : ℕ) := 4*(imageCap n s+gapBits H+2)+15

lemma gap_safe (H : ℕ) : Cell.Safe (slack H) (gapBits H) :=
  (Cell.nat_safe (m:=1) (s:=3) (by decide)).div
    (Cell.nat_safe (m:=2^(2*H+2)) (by rw [Nat.size_pow]))

lemma radius_safe (H : ℕ) : Cell.Safe (radiusSq H) (radiusBits H) :=
  (gap_safe H).mul (gap_safe H)

def check (E : State n) (H : ℕ) (a : Vec n) : Option (Option ℚ) × ℕ :=
  let q := quad E a
  let g := radiusSq H
  let t := QueryBits.lt g.val q.val
  let w := q.work+g.work+t.2+2*(2*H+4)+3
  if t.1 then (none,w)
  else
    let z := readLevel E H a
    (some z.1,w+z.2)

lemma check_eq (E : State n) (H : ℕ) (a : Vec n) :
    (check E H a).1 = if (radiusSq H).val < (quad E a).val then none else
      some (readLevel E H a).1 := by
  simp only [check,QueryBits.lt_iff]; split <;> rfl

lemma check_ok {P : Set (V n)} {E : State n} {H : ℕ} {a : Vec n}
    (hp : Hull P H) (hc : P ⊆ E.carrier) (ha : clears 1 a) :
    match (check E H a).1 with
    | none => ¬ Narrow E H a
    | some v => Narrow E H a ∧ Equation P a v := by
  rw [check_eq]
  by_cases h : (radiusSq H).val < (quad E a).val
  · rw [if_pos h]; exact not_le.mpr h
  · rw [if_neg h]; exact ⟨le_of_not_gt h,read_ok hp hc ha (le_of_not_gt h)⟩

def checkCost (n s H : ℕ) :=
  let q := quadCap n s
  let g := radiusBits H
  let z := leftBits n s H
  Cell.cap q+Cell.cap g+QueryBits.bound (g+q)+2*(2*H+4)+3+
    (Cell.cap z+z+postCost 3 z H)

lemma check_le {E : State n} {a : Vec n} {s : ℕ}
    (hc : ∀ i, rational (E.c i) ≤ s)
    (hQ : ∀ i j, rational (E.Q i j) ≤ s) (ha : ∀ i, rational (a i) ≤ s) (H : ℕ) :
    (check E H a).2 ≤ checkCost n s H := by
  have h (i : Fin n) : Cell.Safe (Cell.read (a i)) s := Cell.read_safe (ha i)
  have hi (i) : Cell.Safe (image E a i) (imageCap n s) :=
    Cell.dot_safe (fun j => Cell.read_safe (hQ i j)) h
  have hq : Cell.Safe (quad E a) (quadCap n s) := Cell.dot_safe h hi
  have hl : Cell.Safe (left E H a) (leftBits n s H) :=
    (Cell.dot_safe h (fun j => Cell.read_safe (hc j))).sub (gap_safe H)
  have hg := radius_safe H
  have ht := (QueryBits.lt_cost_le _ _).trans (QueryBits.bound_mono (Nat.add_le_add hg.1 hq.1))
  have hb := Nat.add_le_add_right (Nat.add_le_add_right
    (Nat.add_le_add (Nat.add_le_add hq.2 hg.2) ht) (2*(2*H+4))) 3
  have hp := (post_spec H (c:=![(1:ℚ)]) (y:=![(left E H a).val]) (C:=3)
    (Q:=leftBits n s H) (by simp [rationalVector_eq_sum])
    (by simpa [rationalVector_eq_sum] using hl.1)).2.2
  simp only [check,checkCost,readLevel]
  split
  · exact hb.trans (Nat.le_add_right _ _)
  · exact Nat.add_le_add hb (Nat.add_le_add (Frame.put_le hl) hp)

lemma rate {ι : Type*} {L d s H : ι → ℕ} (hn : Rate L d) (hs : Rate L s) (hh : Rate L H) :
    Rate L (fun i => checkCost (d i) (s i) (H i)) := by
  have a := Rate.const L 1
  have b := Rate.const L 2
  have t := Rate.const L 3
  have f := Rate.const L 4
  have u := b.mul hh
  have v := hn.mul hs
  have im := (b.mul (v.add v)).add t
  have q := (b.mul (v.add (hn.mul im))).add t
  have g := (b.mul ((t.add (((u.add b).add a).add b)).add b)).add t
  have y := (b.mul (g.add g)).add t
  have z := (f.mul ((im.add g).add b)).add (Rate.const L 15)
  have init := (((q.cap.add y.cap).add (y.add q).bits).add (b.mul (u.add f))).add t
  exact init.add ((z.cap.add z).add (t.post z hh).1)

end EllipsoidCut.Grid.Reduce
