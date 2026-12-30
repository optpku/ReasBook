/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap07.section_7_5.ch7_sec7_5_theorem_7_26.ReplayPolar

/-! Uniform length and costs of the sequential polar programs recovered
from arbitrary point/ray representations used by FixedQuery.optimize. -/
namespace EllipsoidCut.Grid.Replay
open EncodingSize FixedQuery Homogeneous
open scoped Matrix Pointwise
variable {n m k t : ℕ}

def program (p : Plan n) := Truncate.clip 0 (decode p).plan

def clipCost (n : ℕ) := 2*((n+1)+(n+1))*((n+1)*(n+1+25)+8)+4

def compileCost (p : Plan n) := (decode p).work+clipCost n

lemma uniform {ι : Type*} {len dim : ι → ℕ} {P : ∀ i, Set (V (dim i))}
    (hd : ∀ i, dim i ≤ len i) (p : ∀ i, Plan (dim i)) (ho : ∀ i, Original (P i) (p i))
    (π : Polynomial ℕ) (speed : ∀ i, ((p i).run 0).2 ≤
      π.eval (len i+rationalVector (0 : Vec (dim i)))) :
    Rate len (fun i => compileCost (p i)) ∧
    IsWellDescribedFamily (fun i => len i+1) (fun i => dim i+1) (fun i => polar (P i)) ∧
    (∀ i, Slack.Scan (polar (P i)) (program (p i))) ∧
    ∃ σ : Polynomial ℕ, ∀ i x, ((program (p i)).run x).2 ≤
      σ.eval (len i+1+rationalVector x) := by
  let L := fun i => len i+1
  let U := fun i => len i+π.eval (len i+2*dim i)
  have hu (i) : ((p i).run 0).2 ≤ U i := by
    have hz : rationalVector (0:Vec (dim i)) ≤ 2*dim i := by
      rw [Nat.mul_comm]
      exact vec_le fun _ => by change rational 0 ≤ 2; decide
    exact ((speed i).trans (poly_mono π (Nat.add_le_add_left hz _))).trans (Nat.le_add_left _ _)
  have h (i) := decode_spec (ho i) ((hd i).trans (Nat.le_add_right _ _)) (hu i)
  have l : Rate len len := Rate.small fun _ => le_rfl
  have d : Rate len dim := Rate.small hd
  have a := Rate.const len 1
  have b := Rate.const len 2
  have t := Rate.const len 3
  have f := Rate.const len 6
  have u : Rate len U := l.add ((l.add (b.mul d)).eval π)
  have M := Frame.move_rate d u u
  have W := (u.add M).add f
  have D : Rate len (fun i => unitCost (dim i) (U i)) :=
    (t.mul (((u.add u).add f))).add (t.mul M)
  have N := d.add a
  have C := ((b.mul (N.add N)).mul ((N.mul (N.add (Rate.const len 25))).add
    (Rate.const len 8))).add (Rate.const len 4)
  have cp : Rate len (fun i => compileCost (p i)) := by
    obtain ⟨ρ,hρ⟩ := (u.mul D).add C
    exact ⟨ρ,fun i => (Nat.add_le_add_right ((h i).2.trans
      (Nat.mul_le_mul_right _ (hu i))) (clipCost (dim i))).trans (hρ i)⟩
  let B := fun i => width (dim i) (U i)
  have hb : Rate L B := by
    obtain ⟨ρ,hρ⟩ := W
    exact ⟨ρ,fun i => (hρ i).trans (poly_mono ρ (Nat.le_succ _))⟩
  have ds (i) := (h i).1
  unfold Description at ds
  choose m A c eq hp hm ha hc using ds
  have dl (i) : dim i+1 ≤ L i := Nat.succ_le_succ (hd i)
  have hs : IsWellDescribedFamily L (fun i => dim i+1) (fun i => support (P i)) := by
    obtain ⟨ρ,hρ⟩ := hb
    exact (isWellDescribedFamily_iff _ _ _).mpr ⟨ρ,fun i => ⟨dl i,m i,A i,c i,eq i,
      fun j k => (ha i j k).trans (hρ i),fun j => (hc i j).trans (hρ i)⟩⟩
  have ht := Truncate.region_family hs (Rate.const L 0)
  obtain ⟨σ,hσ⟩ := Truncate.test_rate dl (Rate.const L 0) hb
  refine ⟨cp,by simp only [polar_region]; exact ht,fun i => ?_,σ,fun i x => ?_⟩
  · simp only [program,polar_region,eq,hp]
    exact ⟨_,_,_,Truncate.region_eq _ _ _,Truncate.clip_eq _ _ _⟩
  · simp only [program,hp]
    have hu' : U i ≤ B i := (Nat.le_add_right _ _).trans (Nat.le_add_right _ _)
    exact (Truncate.test_le ((hm i).trans ((hu i).trans hu')) (ha i)
      (fun j => (hc i j).trans (Nat.le_add_right _ 2)) _ _).trans (hσ i x)

end EllipsoidCut.Grid.Replay
