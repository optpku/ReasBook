/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap07.section_7_5.ch7_sec7_5_theorem_7_26.InteriorPoint

/-! Allow arithmetic after an oracle call without expanding a decision tree.
This is the callback version of the existing loop, score and batch drivers.
Their precision, arithmetic, counter schedules and cost bounds are unchanged. -/
namespace EllipsoidCut.Grid.Callback
open EncodingSize
open scoped Matrix
variable {n : ℕ}

structure Code (n : ℕ) where
  run : Vec n → FixedQuery.Action n × ℕ
  written : ∀ q {a b}, (run q).1 = .cut a b → rationalVector a ≤ (run q).2

def loop (p : Code n) (c : Vec n) (T : ℕ) : ℕ → ℕ → State n → Answer n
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

def oracle (p : Code n) (x : Vec n) := (p.run x).1

theorem loop_spec (hn : 1 < n) (p : Code n) (c : Vec n) {B C T U : ℕ}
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
      have ha := p.written E.c e
      by_cases hz : a = 0
      · rw [if_pos hz,if_pos hz]
        exact ⟨rfl,by simp [Sized],by dsimp; omega⟩
      · rw [if_neg hz,if_neg hz,step_eq]
        obtain ⟨he,hsize,hcost⟩ := ih _ ht'' _ (g.step hn hz)
        have hs := step_le (A:=C+U) g ht' (a:=a) (by omega)
        exact ⟨he,hsize,by dsimp only; omega⟩
    | _ => exact ⟨rfl,by simp [Sized],by dsimp; omega⟩

def run (p : Code n) (c : Vec n) (B T : ℕ) : Answer n :=
  let r := loop p c T T 0 (start n B).store
  (r.1,initialCost n B + r.2)

def score (B b H : ℕ) (p : Code n) (c : Vec n) : Option ℚ × ℕ :=
  let D := valueBits H c
  let r := run p c B (iterations n B (b+digits B D c))
  match r.1 with
  | none => (none,1+r.2)
  | some y =>
    let z := post D c y
    (z.1,1+r.2+z.2)

theorem score_spec (hn : 1 < n) (B b H : ℕ) (p : Code n) (c : Vec n)
    {W U : ℕ} (hw : rationalVector c ≤ W)
    (hu : ∀ q, rationalVector q ≤ querySize n B (rounds n B b H W) → (p.run q).2 ≤ U) :
    (score B b H p c).1 = valueFromSeparation B b H (oracle p) c ∧
    SizeQ (scoreWidth n B b H W) (score B b H p c).1 ∧
    (score B b H p c).2 ≤ scoreCost n B b H W U := by
  let d := valueBits H c
  let t := iterations n B (b+digits B d c)
  let T := rounds n B b H W
  let Q := querySize n B T
  let r := run p c B t
  have hd : d ≤ precisionBits W H := by unfold d valueBits precisionBits; omega
  have ht : t ≤ T := by
    unfold t T rounds digits normBits iterations
    gcongr
  have hq : querySize n B t ≤ Q := Nat.mul_le_mul_left _ (width_mono ht _ _)
  have hl := loop_spec (B:=B) (T:=t) hn p c le_rfl
    (fun q h => hu q (h.trans hq)) t 0 (by omega) _ (initial n B)
  have hr : r.2 ≤ runCost n B T W U := by
    simp only [r,run,State.store_eq]
    exact (Nat.add_le_add_left hl.2.2 (initialCost n B)).trans (run_mono ht hw)
  have he : r.1 = maximize B (b+digits B d c) (oracle p) c := by
    simp only [r,run,State.store_eq]
    exact hl.1
  unfold score valueFromSeparation solveValue scoreCost
  dsimp only
  rw [← he]
  cases e : r.1 with
  | none => exact ⟨rfl,by simp [SizeQ],(Nat.add_le_add_left hr 1).trans (Nat.le_add_right _ _)⟩
  | some y =>
    have hy : rationalVector y ≤ Q := by
      simp only [r,run,State.store_eq] at e
      exact (hl.2.1 y e).trans hq
    obtain ⟨hz,hs,hc⟩ := post_spec d hw hy
    exact ⟨hz,fun x hx => (hs x hx).trans (result_mono hd),
      Nat.add_le_add (Nat.add_le_add_left hr 1) (hc.trans (post_mono hd))⟩

def batch (B b H : ℕ) (p : Code n) (c : Vec n) : Option (Vec n × ℚ) × ℕ :=
  let N := scale (denom c) B H
  let v := Vector.ofFn (fun i : Fin (n+1) =>
    let z := objectives c N i.val
    let y := score B b H p z.1
    (y.1,z.2+y.2))
  let out := reconstruct N (fun i => (v.get i).1)
  (out.1,batchSetup n B b H (rationalVector c) + (∑ i, (v.get i).2) + out.2)

theorem batch_spec (hn : 1 < n) (B b H : ℕ) (p : Code n) (c : Vec n)
    {U : ℕ} (hu : ∀ q, rationalVector q ≤ queryLimit n B b H (rationalVector c) →
      (p.run q).2 ≤ U) :
    (batch B b H p c).1 = optimize B b H (oracle p) c ∧
    (batch B b H p c).2 ≤ batchCost n B b H (rationalVector c) U := by
  let N := scale (denom c) B H
  let C := rationalVector c
  let W := weightBits n C B H
  let f := fun i : Fin (n+1) => weights c N i.val
  have ho (i : Fin (n+1)) := obj_spec c B H i.val (Nat.le_of_lt_succ i.isLt)
  have hw (i : Fin (n+1)) : rationalVector (f i) ≤ W :=
    weights_size c B H i.val (Nat.le_of_lt_succ i.isLt)
  have hs (i : Fin (n+1)) := score_spec hn B b H p (f i) (hw i) hu
  have hN : N.size+2 ≤ scaleBits C B H := Nat.add_le_add_right (scale_size c B H) 2
  obtain ⟨he,hc⟩ := reconstruct_spec hN (fun i => (hs i).2.1)
  have he' (i : Fin (n+1)) : (objectives c N i.val).1 = f i := (ho i).1
  have hsum := Finset.sum_le_sum (s:=Finset.univ)
    (fun i _ => Nat.add_le_add (ho i).2 (hs i).2.2)
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul] at hsum
  simp only [batch,optimize,Vector.get_ofFn,show scale (denom c) B H = N from rfl,he']
  refine ⟨?_,Nat.add_le_add (Nat.add_le_add_left hsum _) hc⟩
  exact he.trans (congrArg (readScores N) (funext fun i => (hs i).1))

def convertPlan (r : Parameters) (L : ℕ) (p : Code n) (c : Vec n) :=
  let H := r.vertex n L
  let z := batch (n+H) (r.radius n L) H p c
  (z.1,r.setup n L+z.2)

theorem coded_optimization {ι : Type*} {len dim : ι → ℕ}
    {P : ∀ i, Set (V (dim i))} (h : IsWellDescribedFamily len dim P)
    (solver : ∀ i, Code (dim i))
    (ok : ∀ i q, FixedQuery.Separates (P i) q (oracle (solver i) q)) (π : Polynomial ℕ)
    (speed : ∀ i q, ((solver i).run q).2 ≤ π.eval (len i + rationalVector q)) :
    ∃ r : Parameters, ∃ p : Polynomial ℕ, ∀ i, 1 < dim i → Bornology.IsBounded (P i) →
      (interior (P i)).Nonempty → ∀ c : Vec (dim i),
        ∃ x : Vec (dim i),
          (convertPlan r (len i) (solver i) c).1 = some (x,c ⬝ᵥ x) ∧
          FixedQuery.Optimizes (P i) c (.vertex x) ∧
          (convertPlan r (len i) (solver i) c).2 ≤ p.eval (len i+rationalVector c) := by
  obtain ⟨r,hr⟩ := family_parameters h
  obtain ⟨_,hh⟩ := (isWellDescribedFamily_iff len dim P).mp h
  let I := Σ i, Vec (dim i)
  obtain ⟨p,hp⟩ := full_polynomial (ι:=I) r π (dim:=fun i => dim i.1) (len:=fun i => len i.1)
    (bits:=fun i => rationalVector i.2) (fun i => (hh i.1).1)
  refine ⟨r,p,fun i hn hb hi c => ?_⟩
  let H := r.vertex (dim i) (len i)
  let B := dim i+H
  let b := r.radius (dim i) (len i)
  let Q := queryLimit (dim i) B b H (rationalVector c)
  obtain ⟨hout,⟨z,hz⟩,m,v,eq,hw⟩ := hr i hb hi
  obtain ⟨he,hc⟩ := batch_spec hn B b H (solver i) c (U:=π.eval (len i+Q))
    (fun q hq => (speed i q).trans (poly_mono π (Nat.add_le_add_left hq _)))
  obtain ⟨x,hx,ho⟩ := optimize_spec hn hout hz eq hw (oracle:=oracle (solver i))
    (ok i) c
  exact ⟨x,he.trans hx,ho,(Nat.add_le_add_left hc (r.setup (dim i) (len i))).trans (hp ⟨i,c⟩)⟩

lemma conversion_size {r : Parameters} {L : ℕ} {p : Code n} {c x : Vec n} {v : ℚ}
    (h : (convertPlan r L p c).1 = some (x,v)) :
    rationalVector x+rational v ≤ (convertPlan r L p c).2 := by
  simp only [convertPlan,batch] at h ⊢
  exact (reconstruct_size h).trans ((Nat.le_add_left _ _).trans (Nat.le_add_left _ _))

end EllipsoidCut.Grid.Callback
