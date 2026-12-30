/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap07.section_7_5.ch7_sec7_5_theorem_7_26.LoopCost
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap07.section_7_6.ch7_sec7_6_theorem_7_27.WeakSeparate

/-! Bit operations under the §7.5 schoolbook model. The problem oracle
costs one invocation plus transfer of its query and answer. The budget
polynomial supplied by the problem controls only answer lengths. -/
namespace Weak727.Bits
open EllipsoidCut EllipsoidCut.Grid EncodingSize
open scoped Matrix
variable {n : ℕ}

abbrev Probe (n : ℕ) := Vec n → FixedQuery.Action n × ℕ

def Within (f : Probe n) (Q U : ℕ) :=
  ∀ z, rationalVector z ≤ Q → (f z).2 ≤ U ∧
    ∀ a b, (f z).1 = .cut a b → rationalVector a ≤ U

def charged (p : Probe n) (c : Vec n) (T : ℕ) : ℕ → ℕ → State n → Answer n
  | 0, _, _ => (none,1)
  | k+1, t, E =>
    let r := p E.c
    let b := 4*(T+1) + rationalVector E.c + r.2
    match r.1 with
    | .inside =>
      if c = 0 then (some E.c,b+rationalVector c+rationalVector E.c)
      else
        let u := Grid.step t E (-c)
        let f := charged p c T k (t+1) u.1
        let z := Grid.compare c E.c f.1
        (z.1,b+2*rationalVector c+u.2+f.2+z.2)
    | .cut a _ =>
      if a = 0 then (none,b+rationalVector a)
      else
        let u := Grid.step t E a
        let f := charged p c T k (t+1) u.1
        (f.1,b+rationalVector a+u.2+f.2)
    | _ => (none,b)

theorem charged_spec (hn : 1 < n) (p : Probe n) (c : Vec n) {B C T U : ℕ}
    (hc : rationalVector c ≤ C)
    (hu : Within p (querySize n B T) U)
    (k t : ℕ) (ht : t+k ≤ T) (E : State n) (g : Good B t E) :
    (charged p c T k t E).1 = Grid.slide (fun x => (p x).1) c k t E ∧
    Sized (querySize n B T) (charged p c T k t E).1 ∧
    (charged p c T k t E).2 ≤ 1 + k * roundCost n B T C U := by
  induction k generalizing t E with
  | zero => simp [charged,Grid.slide,Sized]
  | succ k ih =>
    have ht' : t ≤ T := by omega
    have hx : rationalVector E.c ≤ querySize n B T :=
      g.query_size.trans (Nat.mul_le_mul_left _ (width_mono ht' n B))
    obtain ⟨hb,hcut⟩ := hu E.c hx
    have ht'' : t+1+k ≤ T := by omega
    have budget : roundCost n B T C U =
        4*(T+1)+querySize n B T+U+2*C+querySize n B T+U+
        stepCost n B T (C+U)+compareCost C (querySize n B T) := rfl
    rw [charged,Grid.slide,Nat.succ_mul k]
    dsimp only
    cases e : (p E.c).1 with
    | inside =>
      dsimp only
      by_cases hz : c = 0
      · rw [if_pos hz,if_pos hz]
        exact ⟨rfl,by simpa [Sized] using hx,by dsimp; omega⟩
      · rw [if_neg hz,if_neg hz,step_eq]
        obtain ⟨he,hsize,hcost⟩ := ih _ ht'' _ (g.step hn (neg_ne_zero.mpr hz))
        obtain ⟨ce,cs,cb⟩ := compare_spec hc hx hsize
        have hs := step_le (A:=C+U) g ht' (a:=-c) (by rw [neg_length]; omega)
        exact ⟨ce.trans (by rw [he]),cs,by dsimp only; omega⟩
    | cut a b =>
      dsimp only
      have ha := hcut a b e
      by_cases hz : a = 0
      · rw [if_pos hz,if_pos hz]
        exact ⟨rfl,by simp [Sized],by dsimp; omega⟩
      · rw [if_neg hz,if_neg hz,step_eq]
        obtain ⟨he,hsize,hcost⟩ := ih _ ht'' _ (g.step hn hz)
        have hs := step_le (A:=C+U) g ht' (a:=a) (by omega)
        exact ⟨he,hsize,by dsimp only; omega⟩
    | _ => exact ⟨rfl,by simp [Sized],by dsimp; omega⟩

def evaluate (p : Probe n) (c : Vec n) (B T : ℕ) : Answer n :=
  let r := charged p c T T 0 (start n B).store
  (r.1,initialCost n B + r.2)

theorem evaluate_spec (hn : 1 < n) (p : Probe n) (c : Vec n) {B T C U : ℕ}
    (hc : rationalVector c ≤ C) (hu : Within p (querySize n B T) U) :
    (evaluate p c B T).1 = Grid.slide (fun z => (p z).1) c T 0 (start n B) ∧
    Sized (querySize n B T) (evaluate p c B T).1 ∧
    (evaluate p c B T).2 ≤ runCost n B T C U := by
  obtain ⟨hr,hs,hcost⟩ := charged_spec hn p c hc hu T 0 (by omega) _ (initial _ B)
  simp only [evaluate,State.store_eq]
  exact ⟨hr,hs,Nat.add_le_add_left hcost _⟩

lemma tail_bits (x : Vec (n+1)) : rationalVector (Matrix.vecTail x) ≤ rationalVector x := by
  simp [rationalVector,Fin.sum_univ_succ,Matrix.vecTail]

lemma pad_bits (x : Vec n) : rationalVector (pad x) = 2 + rationalVector x := by
  simp only [rationalVector,Fin.sum_univ_succ,pad,Matrix.cons_val_zero,Matrix.cons_val_succ]
  rfl

def answerBound {α : Type} (R : ℚ) (size : α → ℕ) (o : α → Option (Vec n))
    (p : Polynomial ℕ) :=
  ∀ q, outputSize (o q) ≤ p.eval (n + rational R + size q)

def tolBits (D : ℕ) := 2*(D+8+2)+3

lemma tol_safe {a : ℚ} {m : ℚ} (hm : rational m ≤ 8) :
    Cell.Safe (Cell.div (Cell.read a) (Cell.read m)) (tolBits (rational a)) :=
  (Cell.read_safe (le_refl _)).div (Cell.read_safe hm)

lemma tol_bits (a m : ℚ) (hm : rational m ≤ 8) :
    rational (a/m) ≤ tolBits (rational a) := by
  simpa only [Cell.div_val,Cell.read] using (tol_safe (a := a) hm).1

def primalProbe (o : SepOracle n) (q : WeakOptimizationQuery n) (z : Vec (n+1)) :
    FixedQuery.Action (n+1) × ℕ :=
  let e := Cell.div (Cell.read q.epsilon) (Cell.read 4)
  let r := subquery q z
  let y := o r
  let work := e.work + r.encodingSize + 1 + outputSize y
  match y with
  | none => (.inside,work)
  | some a => (.cut (pad a) 0,work + rationalVector (pad a) + 2)

lemma primal_eq (o : SepOracle n) (q : WeakOptimizationQuery n) (z : Vec (n+1)) :
    (primalProbe o q z).1 = step o q z := by
  simp only [primalProbe,step]
  cases o (subquery q z) <;> rfl

def primalCost (Q D H : ℕ) :=
  Cell.cap (tolBits D) + (Q + tolBits D) + 1 + H + (2+H) + 2

theorem primal_within {o : SepOracle n} {R : ℚ} {p : Polynomial ℕ}
    (hp : answerBound R WeakSeparationQuery.encodingSize o p)
    (q : WeakOptimizationQuery n) (Q : ℕ) :
    Within (primalProbe o q) Q (primalCost Q (rational q.epsilon)
      (p.eval (n + rational R + (Q + tolBits (rational q.epsilon))))) := by
  intro z hz
  have hq : (subquery q z).encodingSize ≤ Q + tolBits (rational q.epsilon) :=
    Nat.add_le_add ((tail_bits z).trans hz) (tol_bits q.epsilon 4 (by decide))
  have he := (tol_safe (a := q.epsilon) (m := 4) (by decide)).2
  have ho := (hp (subquery q z)).trans (poly_mono p (Nat.add_le_add_left hq (n + rational R)))
  simp only [primalProbe,primalCost]
  cases e : o (subquery q z) <;> rw [e] at ho
  case none => simp only [outputSize] at ho ⊢; exact ⟨by omega,by simp⟩
  case some a =>
    simp only [outputSize,pad_bits] at ho ⊢
    refine ⟨by omega,?_⟩
    intro b d h
    obtain ⟨rfl,rfl⟩ := FixedQuery.Action.cut.inj h
    rw [pad_bits]
    omega

def primalQ (R : ℚ) (q : WeakOptimizationQuery n) :=
  querySize (n+1) (rational R+1) (calls R q)

def queryBound (Q D : ℕ) := Q + tolBits D

theorem primal_queries (hn : 0 < n) (R : ℚ) (o : SepOracle n) (q : WeakOptimizationQuery n) :
    ∀ z ∈ (primalRun R o q).queries,
      (subquery q z).encodingSize ≤ queryBound (primalQ R q) (rational q.epsilon) := by
  intro z hz
  have h := trace_spec (Nat.succ_lt_succ hn) (fun z => (Weak727.step o q z,true))
    (pad q.objective) (calls R q) 0 _ (initial _ (rational R+1)) (N := calls R q) (by omega)
  exact Nat.add_le_add ((tail_bits z).trans (vec_le (h.2.centers z hz)))
    (tol_bits q.epsilon 4 (by decide))

/-- One copy for the padded objective and one for the returned point. -/
def optimizeBilled (R : ℚ) (o : SepOracle n) (q : WeakOptimizationQuery n) : Answer n :=
  let c := pad q.objective
  let r := evaluate (primalProbe o q) c (rational R+1) (calls R q)
  let y := r.1.map Matrix.vecTail
  (y,rationalVector c + r.2 + outputSize y)

def primalBudget (R : ℚ) (q : WeakOptimizationQuery n) (p : Polynomial ℕ) :=
  let Q := primalQ R q
  let C := 2 + rationalVector q.objective
  let D := rational q.epsilon
  let H := p.eval (n + rational R + queryBound Q D)
  C + runCost (n+1) (rational R+1) (calls R q) C (primalCost Q D H) + (1+Q)

theorem optimize_billed {K : Set (V n)} {R : ℚ} (hK : circumscribed K R)
    {o : SepOracle n} (ho : ∀ q, validSep K q (o q)) {p : Polynomial ℕ}
    (hp : answerBound R WeakSeparationQuery.encodingSize o p) (q : WeakOptimizationQuery n) :
    validOpt K q (optimizeBilled R o q).1 ∧
    (optimizeBilled R o q).1 = (Weak727.optimize R o q).1 ∧
    outputSize (optimizeBilled R o q).1 ≤ 1 + primalQ R q ∧
    (optimizeBilled R o q).2 ≤ primalBudget R q p := by
  let hn := Nat.succ_lt_succ hK.1
  let B := rational R + 1
  let c := pad q.objective
  let T := calls R q
  let r := evaluate (primalProbe o q) c B T
  obtain ⟨he,hs,hb⟩ := evaluate_spec hn (primalProbe o q) c (B := B) (T := T)
    (pad_bits q.objective).le (primal_within hp q (primalQ R q))
  have ht := trace_spec hn (fun z => (Weak727.step o q z,true)) c T 0 _
    (initial _ B) (N := T) (by omega)
  simp only [primal_eq] at he
  have ha : r.1 = (primalRun R o q).answer := he.trans ht.1.symm
  have hsol : (optimizeBilled R o q).1 = (Weak727.optimize R o q).1 :=
    congrArg (Option.map Matrix.vecTail) ha
  have hsize : outputSize (r.1.map Matrix.vecTail) ≤ 1 + primalQ R q := by
    cases e : r.1 with
    | none => exact Nat.le_add_right _ _
    | some z => exact Nat.add_le_add_left ((tail_bits z).trans (hs z e)) _
  refine ⟨hsol.symm ▸ (optimize_spec hK ho q).1,hsol,hsize,?_⟩
  exact Nat.add_le_add (Nat.add_le_add (pad_bits q.objective).le hb) hsize

end Weak727.Bits
