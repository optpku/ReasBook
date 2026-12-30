/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap07.section_7_5.ch7_sec7_5_theorem_7_26.ObjectivePhases

/-! Page 320. An empty instance is detected at the first bounded
problem. Otherwise the second separator is constructed using exactly
the point returned by that call, without a supplied anchor. -/
namespace EllipsoidCut.Grid.Objective
open EncodingSize FixedQuery Opaque Truncate
variable {n : ℕ} {ι : Type*} {len dim : ι → ℕ} {P : ∀ i, Set (V (dim i))}

def optimize (a b : Phase) (L : ℕ) (p : Source n) (c : Vec n) : Axis.Result n × ℕ :=
  let z := first a L p c
  let u := L+rationalVector c
  let w := 4*(u+2)+z.2
  match z.1 with
  | none => (.empty,w)
  | some (x,v) =>
    let y := second b u p x c
    match y.1 with
    | none => (.empty,w+y.2)
    | some (d,t) =>
      let r := combine x d v t
      (r.1,w+y.2+r.2)

lemma both {a b : Phase} {L X W : ℕ} {p : Source n} {T : Set (V n)}
    {x c d : Vec n} {v t : ℚ} (hs : Sufficient T (a.scale L))
    (he : (first a L p c).1 = some (x,v))
    (hx : Axis.Correct (Truncate.region T (a.scale L)) c (.finite x v))
    (hc : (first a L p c).2 ≤ X)
    (hy : (second b (L+rationalVector c) p x c).1 = some (d,t))
    (hd : Axis.Correct (Truncate.region (directions T) 0) c (.finite d t))
    (hw : (second b (L+rationalVector c) p x c).2 ≤ W) :
    Axis.Correct T c (optimize a b L p c).1 ∧
    (optimize a b L p c).2 ≤ highCost (L+rationalVector c) X W := by
  have hz := combine_le ((first_paid he).trans hc) ((second_paid hy).trans hw)
  simp only [optimize,he,hy,highCost]
  exact ⟨combine_ok hs hx hd,Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_left hc _) hw) hz⟩

structure Reached (len dim : ι → ℕ) (p : ∀ i, Source (dim i)) (a : Phase) where
  i : ι
  c : Vec (dim i)
  x : Vec (dim i)
  v : ℚ
  hit : (first a (len i) (p i) c).1 = some (x,v)

theorem forward (h : IsWellDescribedFamily len dim P) (p : ∀ i, Source (dim i))
    (ok : ∀ i q, Separates (P i) q ((p i).ask q).1)
    (π : Polynomial ℕ) (speed : ∀ i q, ((p i).ask q).2 ≤ π.eval (len i+rationalVector q)) :
    ∃ a b : Phase, ∃ ρ : Polynomial ℕ, ∀ i c,
      Axis.Correct (P i) c (optimize a b (len i) (p i) c).1 ∧
      (optimize a b (len i) (p i) c).2 ≤ ρ.eval (len i+rationalVector c) := by
  obtain ⟨a,σ,ha⟩ := first_family h p ok π speed
  let J := Reached len dim p a
  let L := fun j : J => len j.i+rationalVector j.c
  let D := fun j : J => dim j.i
  let T := fun j : J => P j.i
  have hl (j : J) : len j.i ≤ L j := Nat.le_add_right _ _
  have ht : IsWellDescribedFamily L D T := by
    obtain ⟨g,hg⟩ := (isWellDescribedFamily_iff _ _ _).mp h
    refine (isWellDescribedFamily_iff _ _ _).mpr ⟨g,fun j => ?_⟩
    obtain ⟨hd,m,A,b,eq,hA,hb⟩ := hg j.i
    exact ⟨hd.trans (hl j),m,A,b,eq,fun i k => (hA i k).trans (poly_mono g (hl j)),
      fun i => (hb i).trans (poly_mono g (hl j))⟩
  have hx (j : J) : realVec j.x ∈ T j := by
    have hv := ((ha j.i).2 j.c).1
    rw [j.hit] at hv
    exact hv.1.1.1
  have hX : Rate L (fun j => rationalVector j.x) :=
    ⟨σ,fun j => (Nat.le_add_right _ _).trans ((first_paid j.hit).trans ((ha j.i).2 j.c).2)⟩
  obtain ⟨b,τ,hb⟩ := second_family ht (fun j => p j.i) (fun j => ok j.i) π
    (fun j q => (speed j.i q).trans (poly_mono π (Nat.add_le_add_right (hl j) _)))
    (fun j => j.x) hx hX
  obtain ⟨ρ,hρ⟩ := high_rate (ι:=Σ i, Vec (dim i)) (L:=fun z => len z.1)
    (C:=fun z => rationalVector z.2) σ τ
  refine ⟨a,b,ρ,fun i c => ?_⟩
  obtain ⟨hv,hc⟩ := (ha i).2 c
  cases he : (first a (len i) (p i) c).1 with
  | none =>
    rw [he] at hv
    have he' : P i = ∅ := Set.not_nonempty_iff_eq_empty.mp fun hp =>
      Set.not_nonempty_iff_eq_empty.mpr hv ((ha i).1.nonempty hp)
    have hu := hρ ⟨i,c⟩
    dsimp only [highCost] at hu
    simp only [optimize,he]
    exact ⟨he',by omega⟩
  | some y =>
    obtain ⟨x,v⟩ := y
    rw [he] at hv
    let j : J := ⟨i,c,x,v,he⟩
    obtain ⟨⟨d,t,hd,ho⟩,hw⟩ := hb j c
    obtain ⟨hey,hty⟩ := both (b:=b) (ha i).1 he hv hc hd ho hw
    exact ⟨hey,hty.trans (hρ ⟨i,c⟩)⟩

theorem forward_tree (h : IsWellDescribedFamily len dim P) (p : ∀ i, LinearSeparationSolver (P i))
    (π : Polynomial ℕ)
    (speed : ∀ i q, ((p i).program.run q).2 ≤ π.eval (len i+rationalVector q)) :
    ∃ a b : Phase, ∃ ρ : Polynomial ℕ, ∀ i c,
      Axis.Correct (P i) c (optimize a b (len i) (source (p i).program) c).1 ∧
      (optimize a b (len i) (source (p i).program) c).2 ≤ ρ.eval (len i+rationalVector c) :=
  forward h (fun i => source (p i).program) (fun i q => ((p i).execution q).1) π speed

end EllipsoidCut.Grid.Objective
