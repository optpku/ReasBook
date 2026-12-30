/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap07.section_7_5.ch7_sec7_5_claim_2
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap07.section_7_5.ch7_sec7_5_theorem_7_26.StepCost
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap07.section_7_5.ch7_sec7_5_theorem_7_26.GridSearch

/-! Branch-sensitive cost of the finite precision loop, including calls to
the actual separation plan and comparison of feasible incumbents. -/
namespace EllipsoidCut.Grid
open EncodingSize
open scoped Matrix
variable {n : ℕ}

lemma poly_mono (p : Polynomial ℕ) {x y : ℕ} (h : x ≤ y) : p.eval x ≤ p.eval y := by
  rw [Polynomial.eval_eq_sum,Polynomial.eval_eq_sum,Polynomial.sum,Polynomial.sum]
  exact Finset.sum_le_sum fun _ _ => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h _)

lemma cut_length (p : FixedQuery.Plan n) (x : Vec n) {a : Vec n} {b : ℚ}
    (he : (p.run x).1.1 = .cut a b) : rationalVector a ≤ (p.run x).2 := by
  induction p with
  | emit y =>
    cases y <;> simp [FixedQuery.Plan.run,FixedQuery.Action.write] at he
    obtain ⟨rfl,rfl⟩ := he
    simp only [FixedQuery.Plan.run,FixedQuery.Action.write]
    omega
  | test u r yes no ih jh =>
    simp only [FixedQuery.Plan.run] at he ⊢
    split at he <;> rename_i hb
    · rw [if_pos hb]
      exact (ih he).trans (Nat.le_add_left _ _)
    · rw [if_neg hb]
      exact (jh he).trans (Nat.le_add_left _ _)

lemma code_cost (p : SeparationCode n) (x : Vec n) :
    (p.run x).2 ≤ p.budget.eval (rationalVector x) := by
  cases p with
  | direct p => exact p.cost_le x
  | viaPolar p => exact polarRun_le p x

lemma code_cut (p : SeparationCode n) (x : Vec n) {a : Vec n} {b : ℚ}
    (he : (p.run x).1 = .cut a b) : rationalVector a ≤ (p.run x).2 := by
  cases p with
  | direct p => exact cut_length p x he
  | viaPolar p =>
    simp only [SeparationCode.run,polarRun,polarPost] at he ⊢
    cases h : (p.run x).1.1 <;> rw [h] at he <;> try contradiction
    dsimp only at he
    split at he
    · cases he
      exact (Nat.le_add_right _ _).trans ((vertex_size_le p x _ h).trans (Nat.le_add_right _ _))
    · contradiction

abbrev Answer (n : ℕ) := Option (Vec n) × ℕ
def Sized (s : ℕ) (out : Option (Vec n)) := ∀ x ∈ out, rationalVector x ≤ s

def compare (c x : Vec n) : Option (Vec n) → Answer n
  | none => (some x, 1 + rationalVector x)
  | some y =>
    let d := QueryBits.dot c x
    let e := QueryBits.dot c y
    let r := QueryBits.lt d.1 e.1
    let z := if r.1 then y else x
    (some z,d.2+e.2+r.2+1+rationalVector z)

def compareCost (C Q : ℕ) :=
  2*QueryBits.bound (C+Q) + QueryBits.bound (2*(2*(C+Q)+3)) + 1 + Q

lemma compare_spec {c x : Vec n} {out : Option (Vec n)} {C Q : ℕ}
    (hc : rationalVector c ≤ C) (hx : rationalVector x ≤ Q) (ho : Sized Q out) :
    (compare c x out).1 = best c x out ∧ Sized Q (compare c x out).1 ∧
    (compare c x out).2 ≤ compareCost C Q := by
  cases out with
  | none =>
    refine ⟨rfl,by simpa [Sized,compare] using hx,?_⟩
    simp only [compare,compareCost]; omega
  | some y =>
    have hy := ho y rfl
    have cost (z : Vec n) (hz : rationalVector z ≤ Q) :=
      (QueryBits.dot_cost_le c z).trans (QueryBits.bound_mono (Nat.add_le_add hc hz))
    have len (z : Vec n) (hz : rationalVector z ≤ Q) :=
      (QueryBits.dot_size_le c z).trans (show _ ≤ 2*(C+Q)+3 by omega)
    have cmp := (QueryBits.lt_cost_le (QueryBits.dot c x).1 (QueryBits.dot c y).1).trans
      (QueryBits.bound_mono (show _ ≤ 2*(2*(C+Q)+3) by have := len x hx; have := len y hy; omega))
    have cx := cost x hx
    have cy := cost y hy
    simp only [compare,best,QueryBits.lt_iff,compareCost]
    rw [show c ⬝ᵥ x = (QueryBits.dot c x).1 by rw [QueryBits.dot_eq]; rfl,
      show c ⬝ᵥ y = (QueryBits.dot c y).1 by rw [QueryBits.dot_eq]; rfl]
    split <;> refine ⟨rfl,?_,by omega⟩ <;> simp only [Sized,Option.mem_def,Option.some.injEq,forall_eq'] <;> assumption

/-- One control bit for a terminal node. Charge a full zero scan for the
normal or objective, a sign-copy for negation, query transfer and result
copying. Budget counters use fixed registers for all iterations. -/
def loop (p : SeparationCode n) (c : Vec n) (T : ℕ) : ℕ → ℕ → State n → Answer n
  | 0, _, _ => (none,1)
  | k+1, t, E =>
    let r := p.run E.c
    let b := 4*(T+1) + rationalVector E.c + r.2
    match r.1 with
    | .inside =>
      if c = 0 then (some E.c,b+rationalVector c+rationalVector E.c)
      else
        let u := step t E (-c)
        let f := loop p c T k (t+1) u.1
        let z := compare c E.c f.1
        (z.1,b+2*rationalVector c+u.2+f.2+z.2)
    | .cut a _ =>
      if a = 0 then (none,b+rationalVector a)
      else
        let u := step t E a
        let f := loop p c T k (t+1) u.1
        (f.1,b+rationalVector a+u.2+f.2)
    | _ => (none,b)

def querySize (n B T : ℕ) := n * width n B T
def roundCost (n B T C U : ℕ) :=
  let Q := querySize n B T
  4*(T+1)+Q+U+2*C+Q+U+stepCost n B T (C+U)+compareCost C Q

def oracle (p : SeparationCode n) (x : Vec n) := (p.run x).1

lemma neg_length (c : Vec n) : rationalVector (-c) = rationalVector c := by
  simp [rationalVector_eq_sum]

/-- U is a bound on bills of the given program for queries up to Q bits.
This reusable lemma also applies with one budget for a family of plans. -/
theorem loop_spec (hn : 1 < n) (p : SeparationCode n) (c : Vec n) {B C T U : ℕ}
    (hc : rationalVector c ≤ C)
    (hu : ∀ q, rationalVector q ≤ querySize n B T → (p.run q).2 ≤ U)
    (k t : ℕ) (ht : t+k ≤ T) (E : State n) (g : Good B t E) :
    (loop p c T k t E).1 = slide (oracle p) c k t E ∧
    Sized (querySize n B T) (loop p c T k t E).1 ∧
    (loop p c T k t E).2 ≤ 1 + k * roundCost n B T C U := by
  induction k generalizing t E with
  | zero => simp [loop,slide,Sized]
  | succ k ih =>
    have ht' : t ≤ T := by omega
    have hx : rationalVector E.c ≤ querySize n B T :=
      g.query_size.trans (Nat.mul_le_mul_left _ (width_mono ht' n B))
    have hb := hu E.c hx
    have ht'' : t+1+k ≤ T := by omega
    have budget : roundCost n B T C U =
        4*(T+1)+querySize n B T+U+2*C+querySize n B T+U+
        stepCost n B T (C+U)+compareCost C (querySize n B T) := rfl
    rw [loop,slide,Nat.succ_mul k]
    simp only [oracle]
    cases e : (p.run E.c).1 with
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
      have ha := code_cut p E.c e
      by_cases hz : a = 0
      · rw [if_pos hz,if_pos hz]
        exact ⟨rfl,by simp [Sized],by dsimp; omega⟩
      · rw [if_neg hz,if_neg hz,step_eq]
        obtain ⟨he,hsize,hcost⟩ := ih _ ht'' _ (g.step hn hz)
        have hs := step_le (A:=C+U) g ht' (a:=a) (by omega)
        exact ⟨he,hsize,by dsimp only; omega⟩
    | _ => exact ⟨rfl,by simp [Sized],by dsimp; omega⟩

def initialCost (n B : ℕ) := n*(2+n*(2*B+4)) + 2*B+1
def run (p : SeparationCode n) (c : Vec n) (B T : ℕ) : Answer n :=
  let r := loop p c T T 0 (start n B).store
  (r.1,initialCost n B + r.2)

def runCost (n B T C U : ℕ) := initialCost n B + (1+T*roundCost n B T C U)

theorem run_spec (hn : 1 < n) (p : SeparationCode n) (c : Vec n) (B T : ℕ) :
    (run p c B T).1 = slide (oracle p) c T 0 (start n B) ∧
    Sized (querySize n B T) (run p c B T).1 ∧
    (run p c B T).2 ≤ runCost n B T (rationalVector c) (p.budget.eval (querySize n B T)) := by
  obtain ⟨hr,hs,hc⟩ := loop_spec hn p c le_rfl
    (fun q h => (code_cost p q).trans (poly_mono p.budget h))
    T 0 (show 0 + T ≤ T by omega) _ (initial n B)
  simp only [run,State.store_eq]
  exact ⟨hr,hs,Nat.add_le_add_left hc _⟩

end EllipsoidCut.Grid
