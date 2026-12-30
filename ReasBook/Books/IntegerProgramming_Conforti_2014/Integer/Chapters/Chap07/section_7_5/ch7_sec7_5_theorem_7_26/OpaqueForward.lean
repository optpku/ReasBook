/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap07.section_7_5.ch7_sec7_5_theorem_7_26.OpaquePrimal

/-! Optimize without a boundedness promise. The second bounded problem
is formed only if the first one produced an anchor. -/
namespace EllipsoidCut.Grid.Opaque
open EncodingSize FixedQuery Homogeneous Truncate
open scoped Matrix
variable {n m : ℕ}

def high (s : Primal) (r : Direction) (L : ℕ) (p : Source n) (c : Vec n) :
    Axis.Result n × ℕ :=
  let z := primal s L p c
  let u := L+rationalVector c
  let b := 4*(u+2)+z.2
  match z.1 with
  | none => (.empty,b)
  | some (x,v) =>
    let y := direction r u p x c
    match y.1 with
    | none => (.empty,b+y.2)
    | some (d,w) =>
      let a := combine x d v w
      (a.1,b+y.2+a.2)

def highCost (U X W : ℕ) := 4*(U+2)+X+W+combineCost X W

lemma high_spec {P : Set (V n)} {s : Primal} {r : Direction} {L X W : ℕ} {p : Source n}
    {x c d : Vec n} {v w : ℚ} (h : Sufficient P (s.height L))
    (he : (primal s L p c).1 = some (x,v))
    (hx : Axis.Correct (Truncate.region P (s.height L)) c (.finite x v))
    (hc : (primal s L p c).2 ≤ X)
    (hd : let y := direction r (L+rationalVector c) p x c
          y.1 = some (d,w) ∧ Axis.Correct (Truncate.region (directions P) 0) c (.finite d w) ∧
          rationalVector d+rational w ≤ y.2 ∧ y.2 ≤ W) :
    Axis.Correct P c (high s r L p c).1 ∧
    (high s r L p c).2 ≤ highCost (L+rationalVector c) X W := by
  obtain ⟨hy,ho,hl,hw⟩ := hd
  have hz := combine_le ((primal_size he).trans hc) (hl.trans hw)
  simp only [high,he,hy,highCost]
  exact ⟨combine_ok h hx ho,Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_left hc _) hw) hz⟩

lemma high_rate (σ τ : Polynomial ℕ) {ι : Type*} {L C : ι → ℕ} :
    Rate (fun i => L i+C i) (fun i => highCost (L i+C i)
      (σ.eval (L i+C i)) (τ.eval (L i+C i+C i))) := by
  let S := fun i => L i+C i
  have a : Rate S S := Rate.small fun _ => le_rfl
  have c : Rate S C := Rate.small fun _ => Nat.le_add_left _ _
  have x := a.eval σ
  have w := (a.add c).eval τ
  have b := Rate.const S 2
  have t := ((((Rate.const S (rational 0)).add w).bits.add b).add x).add w
  exact ((((Rate.const S 4).mul (a.add b)).add x).add w).add (t.add x)

theorem uniform_high {ι : Type*} {len dim : ι → ℕ} {P : ∀ i, Set (V (dim i))}
    (h : IsWellDescribedFamily len dim P) (p : ∀ i, Source (dim i))
    (ok : ∀ i q, Separates (P i) q ((p i).ask q).1)
    (π : Polynomial ℕ) (speed : ∀ i q, ((p i).ask q).2 ≤ π.eval (len i+rationalVector q)) :
    ∃ s : Primal, ∃ r : Direction, ∃ ρ : Polynomial ℕ, ∀ i, 1 < dim i →
      P i = ∅ ∨ (interior (P i)).Nonempty → ∀ c : Vec (dim i),
      Axis.Correct (P i) c (high s r (len i) (p i) c).1 ∧
      (high s r (len i) (p i) c).2 ≤ ρ.eval (len i+rationalVector c) := by
  obtain ⟨s,σ,hs⟩ := uniform_primal h p ok π speed
  let I := Σ i, Vec (dim i)
  let J := {z : I // 1 < dim z.1 ∧ (interior (P z.1)).Nonempty}
  let L := fun j : J => len j.val.1+rationalVector j.val.2
  let D := fun j : J => dim j.val.1
  let T := fun j : J => P j.val.1
  have hl (j : J) : len j.val.1 ≤ L j := Nat.le_add_right _ _
  have ht : IsWellDescribedFamily L D T := by
    obtain ⟨g,hg⟩ := (isWellDescribedFamily_iff _ _ _).mp h
    refine (isWellDescribedFamily_iff _ _ _).mpr ⟨g,fun j => ?_⟩
    obtain ⟨hd,m,A,b,eq,ha,hb⟩ := hg j.val.1
    exact ⟨hd.trans (hl j),m,A,b,eq,fun i k => (ha i k).trans (poly_mono g (hl j)),
      fun i => (hb i).trans (poly_mono g (hl j))⟩
  have good (j : J) :=
    ((hs j.val.1).2 j.val.2 j.property.1).2.2 j.property.2
  choose x hx ho using good
  have hX : Rate L (fun j => rationalVector (x j)) :=
    ⟨σ,fun j => (Nat.le_add_right _ _).trans ((primal_size (hx j)).trans
      ((hs j.val.1).2 j.val.2 j.property.1).1)⟩
  obtain ⟨r,τ,hr⟩ := uniform_direction ht (fun j => p j.val.1) (fun j => ok j.val.1) π
    (fun j q => (speed j.val.1 q).trans (poly_mono π (Nat.add_le_add_right (hl j) _)))
    x (fun j => (ho j).1.1) hX
  obtain ⟨ρ,hρ⟩ := high_rate (ι:=I) (L:=fun z => len z.1) (C:=fun z => rationalVector z.2) σ τ
  refine ⟨s,r,ρ,fun i hn hi c => ?_⟩
  obtain ⟨hc,he,_⟩ := (hs i).2 c hn
  rcases hi with h0|hi
  · simp only [high,he h0]
    have hp := hρ ⟨i,c⟩
    dsimp only [highCost] at hp
    exact ⟨h0,by omega⟩
  · let j : J := ⟨⟨i,c⟩,hn,hi⟩
    obtain ⟨d,w,hd⟩ := hr j (by change 0 < dim i; omega) hi c
    obtain ⟨ha,hb⟩ := high_spec (r:=r) (hs i).1 (hx j) ⟨ho j,rfl⟩ hc hd
    exact ⟨ha,hb.trans (hρ ⟨i,c⟩)⟩

def solve (a b : ℕ) (s : Primal) (r : Direction) (L : ℕ) (p : Plan n) (c : Vec n) :=
  let z := if n ≤ 1 then Axis.low a b L p c else high s r L (source p) c
  (z.1,n+3+z.2)

theorem family_forward {ι : Type*} {len dim : ι → ℕ} {P : ∀ i, Set (V (dim i))}
    (h : IsWellDescribedFamily len dim P) (p : ∀ i, LinearSeparationSolver (P i))
    (π : Polynomial ℕ) (speed : ∀ i q, ((p i).program.run q).2 ≤ π.eval (len i+rationalVector q)) :
    ∃ a b : ℕ, ∃ s : Primal, ∃ r : Direction, ∃ ρ : Polynomial ℕ, ∀ i,
      dim i ≤ 1 ∨ P i = ∅ ∨ (interior (P i)).Nonempty → ∀ c : Vec (dim i),
      Axis.Correct (P i) c (solve a b s r (len i) (p i).program c).1 ∧
      (solve a b s r (len i) (p i).program c).2 ≤ ρ.eval (len i+rationalVector c) := by
  obtain ⟨_,hd⟩ := (isWellDescribedFamily_iff _ _ _).mp h
  obtain ⟨a,b,u,hu⟩ := Axis.low_uniform h p π speed
  obtain ⟨s,r,v,hv⟩ := uniform_high h (fun i => source (p i).program)
    (fun i q => ((p i).execution q).1) π speed
  refine ⟨a,b,s,r,Polynomial.X+3+u+v,fun i hi c => ?_⟩
  have hl := (hd i).1
  simp only [solve,Polynomial.eval_add,Polynomial.eval_X,Polynomial.eval_ofNat]
  split
  · rename_i hn
    obtain ⟨ok,hc⟩ := hu i hn c
    exact ⟨ok,by omega⟩
  · rename_i hn
    obtain ⟨ok,hc⟩ := hv i (lt_of_not_ge hn) (hi.resolve_left hn) c
    exact ⟨ok,by omega⟩

end EllipsoidCut.Grid.Opaque
