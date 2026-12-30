/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap07.section_7_5.ch7_sec7_5_theorem_7_26.RecoveryCost

/-! Compose the finite precision loop, recovery and coordinate reconstruction.
An upper bound on separation costs only needs to hold on the query lengths
proved here. It is not an argument of the executing program. -/
namespace EllipsoidCut.Grid
open EncodingSize
open scoped Matrix
variable {n : ℕ}

lemma run_mono {B t T c C U : ℕ} (h : t ≤ T) (hc : c ≤ C) :
    runCost n B t c U ≤ runCost n B T C U := by
  unfold runCost roundCost stepCost compareCost querySize stepInput scalarCap Cell.cap
    quadCap imageCap width magnitude denominatorBits QueryBits.bound
  dsimp only
  gcongr

lemma post_mono {Q C d D : ℕ} (hd : d ≤ D) :
    postCost C Q d ≤ postCost C Q D := by
  unfold postCost restoreCost shiftCost restoreWidth finalWidth backCap pairBits forwardCap
    shiftWidth stopWidth endpointWidth depth Cell.cap QueryBits.bound
  dsimp only
  gcongr

lemma result_mono {Q C d D : ℕ} (hd : d ≤ D) :
    restoreWidth (stopWidth C Q d) d ≤ restoreWidth (stopWidth C Q D) D := by
  unfold restoreWidth finalWidth pairBits shiftWidth stopWidth endpointWidth depth
  gcongr

def precisionBits (W H : ℕ) := 2*(W+H)+3
def rounds (n B b H W : ℕ) := iterations n B (b+(B+(2*(W+W)+3)+2*precisionBits W H+2))
def scoreWidth (n B b H W : ℕ) :=
  let D := precisionBits W H
  let Q := querySize n B (rounds n B b H W)
  restoreWidth (stopWidth W Q D) D

def scoreCost (n B b H W U : ℕ) :=
  let T := rounds n B b H W
  1+runCost n B T W U + postCost W (querySize n B T) (precisionBits W H)

def score (B b H : ℕ) (p : SeparationCode n) (c : Vec n) : Option ℚ × ℕ :=
  let D := valueBits H c
  let r := run p c B (iterations n B (b+digits B D c))
  match r.1 with
  | none => (none,1+r.2)
  | some y =>
    let z := post D c y
    (z.1,1+r.2+z.2)

theorem score_spec (hn : 1 < n) (B b H : ℕ) (p : SeparationCode n) (c : Vec n)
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
  have hr : r.2 ≤ runCost n B T W U := by
    have hh := loop_spec (B:=B) (T:=t) hn p c le_rfl
      (fun q h => hu q (h.trans hq)) t 0 (by omega) _ (initial n B)
    simp only [r,run,State.store_eq]
    exact (Nat.add_le_add_left hh.2.2 (initialCost n B)).trans (run_mono ht hw)
  have he : r.1 = maximize B (b+digits B d c) (oracle p) c := (run_spec hn p c B t).1
  unfold score valueFromSeparation solveValue scoreCost
  dsimp only
  rw [← he]
  cases e : r.1 with
  | none => exact ⟨rfl,by simp [SizeQ],(Nat.add_le_add_left hr 1).trans (Nat.le_add_right _ _)⟩
  | some y =>
    have hy : rationalVector y ≤ Q := ((run_spec hn p c B t).2.1 y e).trans hq
    obtain ⟨hz,hs,hc⟩ := post_spec d hw hy
    exact ⟨hz,fun x hx => (hs x hx).trans (result_mono hd),
      Nat.add_le_add (Nat.add_le_add_left hr 1) (hc.trans (post_mono hd))⟩

def bump (N i : ℕ) (v : Vec n) (j : Fin n) :=
  Cell.add (Cell.mul (Cell.natural N) (Cell.read (v j))) (Cell.natural (if j.val=i then 1 else 0))

def objectives (c : Vec n) (N : ℕ) : ℕ → Vec n × ℕ
  | 0 => (c,rationalVector c)
  | k+1 =>
    let z := objectives c N k
    let u := Vector.ofFn (bump N k z.1)
    (fun j => (u.get j).val,z.2+∑ j, (n+1+put (u.get j)))

def scaleBits (C B H : ℕ) := C+H+H+B+2+2
def bumpWidth (C B H W : ℕ) := 4*((2*(scaleBits C B H + W)+3)+3)+15
def objCost (n C B H : ℕ) :=
  let s := bumpWidth C B H (weightBits n C B H)
  C+n*(n*(n+1+(Cell.cap s+s)))

lemma obj_spec (c : Vec n) (B H k : ℕ) (hk : k ≤ n) :
    let N := scale (denom c) B H
    (objectives c N k).1 = weights c N k ∧
    (objectives c N k).2 ≤ objCost n (rationalVector c) B H := by
  let N := scale (denom c) B H
  let C := rationalVector c
  let W := weightBits n C B H
  let s := bumpWidth C B H W
  let w := n*(n+1+(Cell.cap s+s))
  suffices aux : (objectives c N k).1 = weights c N k ∧ (objectives c N k).2 ≤ C+k*w from
    ⟨aux.1,aux.2.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hk) _)⟩
  induction k with
  | zero => exact ⟨rfl,by simp [objectives,C]⟩
  | succ k ih =>
    obtain ⟨he,hc⟩ := ih (by omega)
    have hm := weights_size c B H k (by omega)
    have ht (j : Fin n) : Cell.Safe (bump N k (weights c N k) j) s := by
      have hN : N.size+2 ≤ scaleBits C B H := Nat.add_le_add_right (scale_size c B H) 2
      have hw : rational (weights c N k j) ≤ W := (coord_bits _ _).trans hm
      exact ((Cell.nat_safe hN).mul (Cell.read_safe hw)).add (Cell.nat_safe
        (m:=if j.val=k then 1 else 0) (s:=3) (by split <;> decide))
    have hsum : ∑ j, (n+1+put (bump N k (weights c N k) j)) ≤ w := by
      simpa [w] using Finset.sum_le_sum (s:=Finset.univ) (fun j _ =>
        Nat.add_le_add_left (Nat.add_le_add (ht j).2 (ht j).1) (n+1))
    simp only [objectives,Vector.get_ofFn,he,weights,Nat.succ_mul]
    refine ⟨?_,(Nat.add_le_add hc hsum).trans (by omega)⟩
    funext j
    by_cases h : j.val=k <;> simp [bump,Cell.natural,Cell.read,adjust,h]

end EllipsoidCut.Grid

namespace EllipsoidCut.Grid
open EncodingSize
open scoped Matrix
variable {n : ℕ}

def coordWidth (M R : ℕ) := 4*(R+(2*(M+R)+3)+2)+15
def readCost (n M R : ℕ) := n+1+n*(Cell.cap (coordWidth M R)+coordWidth M R)+R

def reconstruct (N : ℕ) (s : Fin (n+1) → Option ℚ) : Option (Vec n × ℚ) × ℕ :=
  if h : ∀ i, (s i).isSome then
    let v := fun i => (s i).get (h i)
    let x := Vector.ofFn (fun i : Fin n => Cell.sub (Cell.read (v i.succ))
      (Cell.mul (Cell.natural N) (Cell.read (v i.castSucc))))
    (some (fun i => (x.get i).val,v 0),n+1+(∑ i, put (x.get i))+rational (v 0))
  else (none,n+1)

lemma reconstruct_spec {N M R : ℕ} {s : Fin (n+1) → Option ℚ}
    (hN : N.size+2 ≤ M) (hs : ∀ i, SizeQ R (s i)) :
    (reconstruct N s).1 = readScores N s ∧ (reconstruct N s).2 ≤ readCost n M R := by
  unfold reconstruct readScores
  split
  · rename_i h
    let v := fun i => (s i).get (h i)
    have hv (i : Fin (n+1)) : rational (v i) ≤ R := hs i _ (Option.some_get (h i)).symm
    have hx (i : Fin n) := (Cell.read_safe (hv i.succ)).sub
      ((Cell.nat_safe hN).mul (Cell.read_safe (hv i.castSucc)))
    simp only [Vector.get_ofFn]
    refine ⟨by simp [Cell.read,Cell.natural],Nat.add_le_add (Nat.add_le_add_left ?_ _) (hv 0)⟩
    simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul] using
      Finset.sum_le_sum (s:=Finset.univ) (fun i _ => Nat.add_le_add (hx i).2 (hx i).1)
  · exact ⟨rfl,by dsimp only [readCost]; omega⟩

/-- Charge a denominator product, shifts and increment, scans of the
objective, and arithmetic for the iteration counts and score margins.
Use the same padded counters for all n+1 objectives. -/
def batchSetup (n B b H C : ℕ) :=
  let W := weightBits n C B H
  let w := n+B+b+H+C+W+scaleBits C B H+rounds n B b H W+8
  (n+1)*32*w^2 + n*w^2 + 6*w

def batch (B b H : ℕ) (p : SeparationCode n) (c : Vec n) : Option (Vec n × ℚ) × ℕ :=
  let N := scale (denom c) B H
  let v := Vector.ofFn (fun i : Fin (n+1) =>
    let z := objectives c N i.val
    let y := score B b H p z.1
    (y.1,z.2+y.2))
  let out := reconstruct N (fun i => (v.get i).1)
  (out.1,batchSetup n B b H (rationalVector c) + (∑ i, (v.get i).2) + out.2)

def queryLimit (n B b H C : ℕ) := querySize n B (rounds n B b H (weightBits n C B H))

def batchCost (n B b H C U : ℕ) :=
  let W := weightBits n C B H
  batchSetup n B b H C + (n+1)*(objCost n C B H+scoreCost n B b H W U) +
    readCost n (scaleBits C B H) (scoreWidth n B b H W)

theorem batch_spec (hn : 1 < n) (B b H : ℕ) (p : SeparationCode n) (c : Vec n)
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

theorem optimize_bits (hn : 1 < n) {P : Set (V n)} {B b H : ℕ}
    (hP : P ⊆ ball 0 (2^B)) {z : V n} (hz : ball z ((2^b)⁻¹) ⊆ P)
    {m : ℕ} {v : Fin m → Vec n}
    (reprP : P = convexHull ℝ (Set.range fun i => FixedQuery.realVec (v i)))
    (hw : ∀ i, rationalVector (v i) ≤ H)
    (s : LinearSeparationSolver P) (c : Vec n) :
    ∃ x : Vec n, (batch B b H (.direct s.program) c).1 = some (x,c ⬝ᵥ x) ∧
      FixedQuery.Optimizes P c (.vertex x) ∧
      (batch B b H (.direct s.program) c).2 ≤ batchCost n B b H (rationalVector c)
        (s.program.budget.eval (queryLimit n B b H (rationalVector c))) := by
  obtain ⟨he,hc⟩ := batch_spec hn B b H (.direct s.program) c (fun q hq =>
    (s.program.cost_le q).trans (poly_mono s.program.budget hq))
  obtain ⟨x,hx,ho⟩ := optimize_spec hn hP hz reprP hw (oracle:=oracle (.direct s.program))
    (fun q => (s.execution q).1) c
  exact ⟨x,he.trans hx,ho,hc⟩

end EllipsoidCut.Grid
