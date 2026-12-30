/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap07.section_7_5.ch7_sec7_5_theorem_7_26.SectionPhase

/-! One program for sequential separators in all dimensions. No emptiness,
boundedness or dimension-of-affine-hull indicator is passed to the program. -/
namespace EllipsoidCut.Grid.Guard
open EncodingSize FixedQuery Homogeneous Truncate
open scoped Matrix
variable {n m : ℕ}

structure Control where
  a : ℕ
  b : ℕ
  K : ℕ
  e : ℕ
  phase : Phase
  settings : Settings

def prepare (K e n L : ℕ) :=
  let U := major K e L
  L+(e+32)*(K+e+L+U+8)^2+readCost n U+4

def run (s : Control) (L : ℕ) (p : Plan n) (c : Vec n) : Axis.Result n × ℕ :=
  if n ≤ 1 then
    let z := Axis.low s.a s.b L p c
    (z.1,n+3+z.2)
  else
    let U := major s.K s.e L
    let w := n+3+prepare s.K s.e n L
    if walk U U p then
      let z := test s.phase L p
      if z.1 then
        let y := Truncate.solve s.settings L p c
        (y.1,w+z.2+y.2)
      else (.empty,w+z.2)
    else (.empty,w)

lemma prepare_rate {ι : Type*} {L d : ι → ℕ} (hd : ∀ i, d i ≤ L i) (K e : ℕ) :
    Rate L (fun i => prepare K e (d i) (L i)) := by
  have l : Rate L L := Rate.small fun _ => le_rfl
  have n : Rate L d := Rate.small hd
  have u := l.maj K e
  have a := Rate.const L 1
  have b := Rate.const L 2
  have f := Rate.const L 4
  have v := (((Rate.const L (K+e)).add l).add u).add (Rate.const L 8)
  have r := b.add (u.mul (b.add ((n.add a).mul ((b.mul (u.add a)).add f))))
  exact ((l.add ((Rate.const L (e+32)).mul (v.pow 2))).add r).add f

theorem uniform {ι : Type*} {len dim : ι → ℕ} {P : ∀ i, Set (V (dim i))}
    (h : IsWellDescribedFamily len dim P) (p : ∀ i, LinearSeparationSolver (P i))
    (π : Polynomial ℕ) (speed : ∀ i x, ((p i).program.run x).2 ≤ π.eval (len i+rationalVector x)) :
    ∃ s : Control, ∃ σ : Polynomial ℕ, ∀ i, dim i ≤ 1 ∨ Slack.Scan (P i) (p i).program →
      ∀ c : Vec (dim i), Axis.Correct (P i) c (run s (len i) (p i).program c).1 ∧
      (run s (len i) (p i).program c).2 ≤ σ.eval (len i+rationalVector c) := by
  obtain ⟨_,hL⟩ := (isWellDescribedFamily_iff _ _ _).mp h
  have hd (i) := (hL i).1
  obtain ⟨a,b,u,hu⟩ := Axis.low_uniform h p π speed
  obtain ⟨s,v,hv⟩ := Truncate.family_optimization h p π speed
  obtain ⟨K,e,hw⟩ := enough h (fun i => (p i).program) π speed
  let U := fun i => major K e (len i)
  let J := {i : ι // Slack.Scan (P i) (p i).program ∧ walk (U i) (U i) (p i).program = true}
  have hl : Rate (fun j : J => len j.val) (fun j => len j.val) := Rate.small fun _ => le_rfl
  obtain ⟨t,w,ht⟩ := phase (P:=fun j : J => P j.val) (fun j => hd j.val)
    (fun j => (p j.val).program) (fun j => j.property.1) (hl.maj K e) (fun j => j.property.2)
  obtain ⟨z,hz⟩ := prepare_rate hd K e
  refine ⟨⟨a,b,K,e,t,s⟩,Polynomial.X+3+z+w+v+u,fun i hi c => ?_⟩
  have hc := hd i
  have hz' := (hz i).trans (poly_mono z (Nat.le_add_right _ (rationalVector c)))
  dsimp only at hz'
  simp only [run,Polynomial.eval_add,Polynomial.eval_X,Polynomial.eval_ofNat]
  split
  · rename_i hn
    obtain ⟨ok,hc⟩ := hu i hn c
    exact ⟨ok,by omega⟩
  · rename_i hn
    have hp : 0 < dim i := by omega
    have hs := hi.resolve_left hn
    split
    · rename_i he
      obtain ⟨ok,hcost⟩ := ht ⟨i,hs,he⟩ hp
      have hb := hcost.trans (poly_mono w (Nat.le_add_right _ (rationalVector c)))
      dsimp only at hb
      split
      · rename_i hy
        obtain ⟨hf,hf'⟩ := hv i hp (ok.mp hy) hs c
        exact ⟨hf,by omega⟩
      · rename_i hy
        exact ⟨Set.not_nonempty_iff_eq_empty.mp (mt ok.mpr hy),by omega⟩
    · rename_i he
      exact ⟨Set.not_nonempty_iff_eq_empty.mp (fun hne => he (hw i hne hs)),by omega⟩

/-- Specialization to the actual separator defined at the original entry.
The witness is only used to name the input plan. The converter takes no
matrix or other representation besides that plan. -/
theorem original_optimization {ι : Type*} {len dim : ι → ℕ} {P : ∀ i, Set (V (dim i))}
    (h : IsWellDescribedFamily len dim P) (w : ∀ i, WellDescribedPolyhedron (P i) (len i))
    (π : Polynomial ℕ) (speed : ∀ i x, ((FixedQuery.separate (w i)).run x).2 ≤
      π.eval (len i+rationalVector x)) :
    ∃ s : Control, ∃ σ : Polynomial ℕ, ∀ i, ∀ c : Vec (dim i),
      Axis.Correct (P i) c (run s (len i) (FixedQuery.separate (w i)) c).1 ∧
      (run s (len i) (FixedQuery.separate (w i)) c).2 ≤ σ.eval (len i+rationalVector c) := by
  let p : ∀ i, LinearSeparationSolver (P i) := fun i =>
    ⟨FixedQuery.separate (w i),FixedQuery.separate_correct (w i)⟩
  obtain ⟨s,σ,hσ⟩ := uniform h p π speed
  exact ⟨s,σ,fun i => hσ i (Or.inr (Slack.original (w i)))⟩

end EllipsoidCut.Grid.Guard
