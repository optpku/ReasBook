/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap07.section_7_5.ch7_sec7_5_theorem_7_26.ObjectiveFace

/-! The bounded reduction has no dimension or interior restriction. -/
namespace EllipsoidCut.Grid.Objective
open EncodingSize FixedQuery Opaque
variable {n : ℕ} {ι : Type*} {len dim : ι → ℕ} {P : ∀ i, Set (V (dim i))}

structure Search where
  r : Parameters
  K : ℕ
  e : ℕ

def setup (s : Search) (L C : ℕ) :=
  let H := major s.K s.e L
  let d := digits C H
  L+C+(s.e+32)*(s.K+s.e+L+C+H+d+8)^2

def bounded (s : Search) (L : ℕ) (p : Source n) (c : Vec n) : Output n :=
  let C := rationalVector c
  let d := digits C (major s.K s.e L)
  let z := exactPoint (threshold s.r L p c) d
  (z.1,setup s L C+z.2)

lemma bounded_paid {s : Search} {L : ℕ} {p : Source n} {c x : Vec n} {t : ℚ}
    (h : (bounded s L p c).1 = some (x,t)) :
    rationalVector x+rational t ≤ (bounded s L p c).2 :=
  (writes _ _ h).trans (Nat.le_add_left _ _)

lemma bounded_rate {L C : ι → ℕ} (s : Search) (σ : Polynomial ℕ) :
    Rate (fun i => L i+C i) (fun i => setup s (L i) (C i)+
      bill σ (L i+C i) (digits (C i) (major s.K s.e (L i)))) := by
  let S := fun i => L i+C i
  have u : Rate S S := Rate.small fun _ => le_rfl
  have l : Rate S L := Rate.small fun _ => Nat.le_add_right _ _
  have c : Rate S C := Rate.small fun _ => Nat.le_add_left _ _
  have h := l.maj s.K s.e
  have t := Rate.const S 3
  have d := ((Rate.const S 2).mul (c.add h)).add t
  have w := (((((Rate.const S (s.K+s.e)).add l).add c).add h).add d).add (Rate.const S 8)
  have a := u.add ((Rate.const S (s.e+32)).mul (w.pow 2))
  obtain ⟨v,r⟩ := value_rate d σ
  have b := (u.add r).eval σ
  exact a.add (v.add (((b.add t).add b).add r))

theorem bounded_family (h : IsWellDescribedFamily len dim P) (p : ∀ i, Source (dim i))
    (ok : ∀ i q, Separates (P i) q ((p i).ask q).1) (π : Polynomial ℕ)
    (speed : ∀ i q, ((p i).ask q).2 ≤ π.eval (len i+rationalVector q)) :
    ∃ s : Search, ∃ σ : Polynomial ℕ, ∀ i, Bornology.IsBounded (P i) → ∀ c,
      let v := bounded s (len i) (p i) c
      Solved (P i) c v.1 ∧ v.2 ≤ σ.eval (len i+rationalVector c) := by
  obtain ⟨r,b,hb⟩ := thresholds h p ok π speed
  obtain ⟨a,ha⟩ := family_generators h
  let s : Search := ⟨r,a.eval 1,a.natDegree⟩
  obtain ⟨σ,hσ⟩ := bounded_rate (ι:=Σ i, Vec (dim i)) (L:=fun z => len z.1)
    (C:=fun z => rationalVector z.2) s b
  refine ⟨s,σ,fun i hi c => ?_⟩
  obtain ⟨k,v,he,hw,_⟩ := ha i hi
  have hh : Reduce.Hull (P i) (major s.K s.e (len i)) :=
    ⟨k,v,he,fun j => (hw j).trans (major_le a _)⟩
  have hz := hb i hi c
  obtain ⟨ho,hc⟩ := exact_ok (p:=threshold r (len i) (p i) c) (c:=c)
    (L:=len i+rationalVector c) hh (fun t => (hz t).1) b
    (fun t => (hz t).2.1) (fun t => (hz t).2.2)
  exact ⟨ho,(Nat.add_le_add_left hc _).trans (hσ ⟨i,c⟩)⟩

end EllipsoidCut.Grid.Objective
