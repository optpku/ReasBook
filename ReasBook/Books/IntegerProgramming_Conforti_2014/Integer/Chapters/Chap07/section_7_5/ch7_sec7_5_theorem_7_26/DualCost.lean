/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap07.section_7_5.ch7_sec7_5_theorem_7_26.DualRequests

/-! Bit costs for projecting a witness back to the original coordinates
and writing the strict inequality, including its right hand side. -/
namespace EllipsoidCut.Grid.DualLevel
open EncodingSize FixedQuery Eliminate
open scoped Matrix
variable {ι : Type*} {n : ℕ}

def answerBits (n Q A : ℕ) := 4*((2*(n*A+n*Q)+3)+rational 1+2)+15

def answerCost (n Q A : ℕ) :=
  let w := answerBits n Q A
  A+(Cell.cap w+w)+2

lemma answer_le {q a : Vec n} {A : ℕ} (ha : rationalVector a ≤ A) :
    (answer q a).2 ≤ answerCost n (rationalVector q) A := by
  have dot : Cell.Safe (Cell.dot (Cell.read ∘ a) (Cell.read ∘ q))
      (2*(n*A+n*rationalVector q)+3) :=
    Cell.dot_safe (fun j => Cell.read_safe ((coord_bits _ j).trans ha))
      (fun j => Cell.read_safe (coord_bits _ j))
  exact Nat.add_le_add_right (Nat.add_le_add ha
    (Frame.put_le (dot.sub (Cell.read_safe (x:=1) le_rfl)))) _

def restoreCost (n Q D W : ℕ) :=
  let S := n+1+(n+1)*3+(D+3)
  let A := extendCost n S W
  A+answerCost (n+1) Q A

lemma extend_mono {S T U W : ℕ} (n : ℕ) (hs : S ≤ T) (hw : U ≤ W) :
    extendCost n S U ≤ extendCost n T W := by
  dsimp only [extendCost,fieldBits,Cell.cap,QueryBits.bound]
  gcongr

lemma restore_le (q : Vec (n+1)) (D : ℕ) (s : Side) {y : Vec n} {W : ℕ}
    (hy : rationalVector y ≤ W) :
    (restoreCut q D s y).2 ≤ restoreCost n (rationalVector q) D W := by
  obtain ⟨h₁,h₂⟩ := extend_le (pin n D s) y
  have h := h₂.trans (extend_mono _ (pin_size _ _ _) hy)
  exact Nat.add_le_add h (answer_le (h₁.trans h))

lemma restore_rate {len dim Q D W : ι → ℕ}
    (hn : Rate len dim) (hq : Rate len Q) (hd : Rate len D) (hw : Rate len W) :
    Rate len (fun i => restoreCost (dim i) (Q i) (D i) (W i)) := by
  have a := hn.add (Rate.const len 1)
  have b := Rate.const len 2
  have t := Rate.const len 3
  have S := (a.add (a.mul t)).add (hd.add t)
  have A := extend_rate hn S hw
  have v := (b.mul ((a.mul A).add (a.mul hq))).add t
  have z := ((Rate.const len 4).mul ((v.add (Rate.const len (rational 1))).add b)).add
    (Rate.const len 15)
  exact A.add ((A.add (z.cap.add z)).add b)

lemma overhead {dim len : ι → ℕ} (hd : ∀ i, dim i+1 ≤ len i)
    (k e : ℕ) (π : Polynomial ℕ) (c : ℕ) :
    ∃ σ : Polynomial ℕ, ∀ (i : ι) (q : Vec (dim i+1)),
      let x := len i+rationalVector q
      let d := exponent k e (dim i) (len i) (rationalVector q)
      let w := π.eval (x+1+c)
      w+3+restoreCost (dim i) (rationalVector q) d w ≤ σ.eval x := by
  let S := fun r : Request dim => r.base len
  have l : Rate S S := Rate.small fun _ => le_rfl
  have q : Rate S (fun r => rationalVector r.q) := Rate.small fun _ => Nat.le_add_left _ _
  have n : Rate S (fun r => dim r.i) := Rate.small fun r =>
    ((Nat.le_succ _).trans (hd r.i)).trans (Nat.le_add_right _ _)
  have w := ((l.add (Rate.const S 1)).add (Rate.const S c)).eval π
  have h := restore_rate n q (request_rate k e hd) w
  obtain ⟨σ,hσ⟩ := (w.add (Rate.const S 3)).add h
  exact ⟨σ,fun i y => hσ ⟨i,y,.zero⟩⟩

end EllipsoidCut.Grid.DualLevel
