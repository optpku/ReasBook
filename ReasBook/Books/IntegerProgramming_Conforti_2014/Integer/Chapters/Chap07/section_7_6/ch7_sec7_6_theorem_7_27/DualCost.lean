/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap07.section_7_6.ch7_sec7_6_theorem_7_27.PrimalCost

namespace Weak727.Bits
open EllipsoidCut EllipsoidCut.Grid EncodingSize
open Matrix
open scoped Matrix
variable {n : ℕ}

/-- Compute, store and scan the difference used as a dual cut. -/
def diff (x y : Vec n) (i : Fin n) :=
  Cell.sub (Cell.read (x i)) (Cell.read (y i))

def difference (x y : Vec n) : Vec n × ℕ :=
  let a := Vector.ofFn (diff x y)
  (fun i => (a.get i).val,∑ i, put (a.get i))

def diffBits (H Y : ℕ) := 4*(H+Y+2)+15

lemma difference_spec {x y : Vec n} {H Y : ℕ} (hx : rationalVector x ≤ H)
    (hy : rationalVector y ≤ Y) :
    (difference x y).1 = x-y ∧
    rationalVector (x-y) ≤ n*diffBits H Y ∧
    (difference x y).2 ≤ n * (Cell.cap (diffBits H Y) + diffBits H Y) := by
  have h (i : Fin n) : Cell.Safe (diff x y i) (diffBits H Y) :=
    (Cell.read_safe ((coord_bits _ i).trans hx)).sub (Cell.read_safe ((coord_bits _ i).trans hy))
  have he : (difference x y).1 = x-y := by
    ext i
    simp [difference,diff,Cell.read]
  refine ⟨he,?_,?_⟩
  · rw [← he]
    exact vec_le fun i => by simpa only [difference,Vector.get_ofFn] using (h i).1
  · simpa only [difference,Vector.get_ofFn,put,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
      smul_eq_mul] using Finset.sum_le_sum (s := Finset.univ) (fun i _ => Nat.add_le_add (h i).2 (h i).1)

def dotTest (t a : Vec n) (b : ℚ) : Bool × ℕ :=
  let d := QueryBits.dot t a
  let s := QueryBits.lt b d.1
  (s.1,d.2+s.2)

def testCost (Q A D : ℕ) := QueryBits.bound (Q+A) + QueryBits.bound (D + (2*(Q+A)+3))

lemma test_spec {t a : Vec n} {b : ℚ} {Q A D : ℕ}
    (ht : rationalVector t ≤ Q) (ha : rationalVector a ≤ A) (hb : rational b ≤ D) :
    ((dotTest t a b).1 = true ↔ b < t ⬝ᵥ a) ∧ (dotTest t a b).2 ≤ testCost Q A D := by
  have hl := (QueryBits.dot_size_le t a).trans (show _ ≤ 2*(Q+A)+3 by omega)
  refine ⟨by simp [dotTest,QueryBits.lt_iff,QueryBits.dot_eq,dotProduct],?_⟩
  exact Nat.add_le_add ((QueryBits.dot_cost_le t a).trans (QueryBits.bound_mono (Nat.add_le_add ht ha)))
    ((QueryBits.lt_cost_le b _).trans (QueryBits.bound_mono (Nat.add_le_add hb hl)))

def fallback (n : ℕ) : Vec (n+1) := vecCons 1 0

lemma fallback_size (n : ℕ) : rationalVector (fallback n) = 3 + n*2 := by
  simp only [fallback,rationalVector,Fin.sum_univ_succ,vecCons,Fin.cons_zero,Fin.cons_succ,
    Pi.zero_apply,Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul]
  rfl

def emitCut (a : Vec n) (w : ℕ) : FixedQuery.Action n × ℕ :=
  (.cut a 0,w + rationalVector a + 2)

def dualProbe (o : OptOracle n) (q : WeakSeparationQuery n) (z : Vec (n+1)) :
    FixedQuery.Action (n+1) × ℕ :=
  let t := vecTail z
  let test := dotTest t t 1
  if test.1 then emitCut (pad t) test.2 else
  let e := Cell.div (Cell.read q.delta) (Cell.read 32)
  let r := objQuery q t
  let ans := o r
  let work := test.2 + e.work + r.encodingSize + 1 + outputSize ans
  match ans with
  | none => (.inside,work)
  | some u =>
    let a := difference u q.point
    let b := Cell.div (Cell.neg (Cell.read q.delta)) (Cell.read 16)
    let chk := dotTest t a.1 b.val
    let w := work + a.2 + b.work + chk.2
    if chk.1 then
      let cost := w + rationalVector a.1
      emitCut (if a.1 = 0 then fallback n else pad a.1) cost
    else (.inside,w)

lemma dual_eq (o : OptOracle n) (q : WeakSeparationQuery n) (z : Vec (n+1)) :
    (dualProbe o q z).1 = (dualAction o q z).1 := by
  have ht (x y : Vec n) (b : ℚ) := (test_spec (t:=x) (a:=y) (b:=b) le_rfl le_rfl le_rfl).1
  have hd (x y : Vec n) := (difference_spec (x:=x) (y:=y) le_rfl le_rfl).1
  simp only [dualProbe,dualAction,dualStep,ht]
  split
  · rfl
  cases o (objQuery q (vecTail z)) with
  | none => rfl
  | some u =>
    simp only [hd,Cell.div_val,Cell.neg,Cell.read,← not_le]
    split_ifs <;> rfl

def dualCost (n Q D H Y : ℕ) :=
  let A := n*diffBits H Y
  testCost Q Q 3 + Cell.cap (tolBits D) + (Q+tolBits D) + 1 + H +
    n * (Cell.cap (diffBits H Y) + diffBits H Y) +
    Cell.cap (tolBits (D+2)) + testCost Q A (tolBits (D+2)) + A +
    (3+n*2+2+A+Q) + 2

lemma dual_within {o : OptOracle n} {R : ℚ} {p : Polynomial ℕ}
    (hp : answerBound R WeakOptimizationQuery.encodingSize o p)
    (q : WeakSeparationQuery n) (Q : ℕ) :
    Within (dualProbe o q) Q (dualCost n Q (rational q.delta)
      (p.eval (n + rational R + queryBound Q (rational q.delta))) (rationalVector q.point)) := by
  intro z hz
  let t := vecTail z
  let D := rational q.delta
  let H := p.eval (n + rational R + queryBound Q D)
  let Y := rationalVector q.point
  let U := dualCost n Q D H Y
  have ht : rationalVector t ≤ Q := (tail_bits z).trans hz
  have hs := (test_spec ht ht (b := 1) (D := 3) (by decide)).2
  have hq : (objQuery q t).encodingSize ≤ Q + tolBits D :=
    Nat.add_le_add ht (tol_bits _ 32 (by decide))
  have he := (tol_safe (a := q.delta) (m := 32) (by decide)).2
  change _ ≤ Cell.cap (tolBits D) at he
  have ho : outputSize (o (objQuery q t)) ≤ H :=
    (hp _).trans (poly_mono p (Nat.add_le_add_left hq _))
  have hw : U = testCost Q Q 3 + Cell.cap (tolBits D) + (Q+tolBits D) + 1 + H +
      n * (Cell.cap (diffBits H Y) + diffBits H Y) +
      Cell.cap (tolBits (D+2)) + testCost Q (n*diffBits H Y) (tolBits (D+2)) +
      n*diffBits H Y + (3+n*2+2+n*diffBits H Y+Q) + 2 := rfl
  have cut (a : Vec (n+1)) (w : ℕ) (hw : w + rationalVector a + 2 ≤ U) :
      (emitCut a w).2 ≤ U ∧ ∀ b d, (emitCut a w).1 = .cut b d → rationalVector b ≤ U := by
    refine ⟨hw,fun b d h => ?_⟩
    obtain ⟨rfl,rfl⟩ := FixedQuery.Action.cut.inj h
    omega
  unfold dualProbe
  dsimp only
  rw [show vecTail z = t from rfl]
  split
  · apply cut
    rw [pad_bits]
    omega
  cases e : o (objQuery q t) <;> rw [e] at ho
  case none =>
    refine ⟨?_,by simp⟩
    change _ ≤ U
    dsimp only
    omega
  case some u =>
    have hu : rationalVector u ≤ H := (Nat.le_add_left _ 1).trans ho
    obtain ⟨hd,ha,hc⟩ := difference_spec hu (show rationalVector q.point ≤ Y from le_rfl)
    let b := Cell.div (Cell.neg (Cell.read q.delta)) (Cell.read 16)
    have hb : Cell.Safe b (tolBits (D+2)) :=
      (Cell.read_safe (show rational q.delta ≤ D from le_rfl)).neg.div
        (Cell.read_safe (show rational 16 ≤ 8 by decide))
    have hm := (test_spec ht ha hb.1).2
    have hw' := hb.2
    unfold b at hm hw'
    dsimp only
    rw [hd]
    split
    · apply cut
      split <;> first | rw [fallback_size]; omega | rw [pad_bits]; omega
    · refine ⟨?_,by simp⟩
      change _ ≤ U
      dsimp only
      omega

end Weak727.Bits
