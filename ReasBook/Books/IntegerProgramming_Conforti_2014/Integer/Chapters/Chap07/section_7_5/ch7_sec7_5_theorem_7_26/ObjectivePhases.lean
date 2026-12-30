/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap07.section_7_5.ch7_sec7_5_theorem_7_26.ObjectiveSlice

/-! The two bounded problems share the same optimization reduction.
Their truncation and row length parameters are independent. -/
namespace EllipsoidCut.Grid.Objective
open EncodingSize FixedQuery Opaque Truncate
variable {n : ℕ} {ι : Type*} {len dim : ι → ℕ} {P : ∀ i, Set (V (dim i))}

structure Phase where
  K : ℕ
  e : ℕ
  s : Search

def Phase.scale (a : Phase) (L : ℕ) := major a.K a.e L
def Phase.init (a : Phase) (L : ℕ) :=
  directionCost a.K a.e L + 32*(L+2)^2

def first (a : Phase) (L : ℕ) (p : Source n) (c : Vec n) : Output n :=
  let z := bounded a.s L (ShapePanel.clip (a.scale L) p) c
  (z.1,a.init L+z.2)

def second (a : Phase) (L : ℕ) (p : Source n) (x c : Vec n) : Output n :=
  let z := bounded a.s (L+1) (atZero p (a.scale L) x) c
  (z.1,a.init L+z.2)

lemma first_paid {a : Phase} {L : ℕ} {p : Source n} {c x : Vec n} {v : ℚ}
    (h : (first a L p c).1 = some (x,v)) :
    rationalVector x+rational v ≤ (first a L p c).2 :=
  (bounded_paid h).trans (Nat.le_add_left _ _)

lemma second_paid {a : Phase} {L : ℕ} {p : Source n} {c x d : Vec n} {v : ℚ}
    (h : (second a L p x c).1 = some (d,v)) :
    rationalVector d+rational v ≤ (second a L p x c).2 :=
  (bounded_paid h).trans (Nat.le_add_left _ _)

lemma phase_rate {L C : ι → ℕ} (a : Phase) (σ : Polynomial ℕ) (k : ℕ) :
    Rate (fun i => L i+C i) (fun i => a.init (L i)+σ.eval (L i+k+C i)) := by
  let S := fun i => L i+C i
  have l : Rate S L := Rate.small fun _ => Nat.le_add_right _ _
  have c : Rate S C := Rate.small fun _ => Nat.le_add_left _ _
  have w := (((Rate.const S (a.K+a.e)).add l).add (l.maj a.K a.e)).add (Rate.const S 8)
  have u := (l.add ((Rate.const S (a.e+32)).mul (w.pow 2))).add (Rate.const S 4)
  have v := (Rate.const S 32).mul ((l.add (Rate.const S 2)).pow 2)
  exact (u.add v).add (((l.add (Rate.const S k)).add c).eval σ)

theorem first_family (h : IsWellDescribedFamily len dim P) (p : ∀ i, Source (dim i))
    (ok : ∀ i q, Separates (P i) q ((p i).ask q).1) (π : Polynomial ℕ)
    (speed : ∀ i q, ((p i).ask q).2 ≤ π.eval (len i+rationalVector q)) :
    ∃ a : Phase, ∃ σ : Polynomial ℕ, ∀ i, Sufficient (P i) (a.scale (len i)) ∧
      ∀ c, let z := first a (len i) (p i) c
           Solved (Truncate.region (P i) (a.scale (len i))) c z.1 ∧
             z.2 ≤ σ.eval (len i+rationalVector c) := by
  obtain ⟨K,e,hs⟩ := family_radius h
  obtain ⟨_,ha⟩ := (isWellDescribedFamily_iff _ _ _).mp h
  have l : Rate len len := Rate.small fun _ => le_rfl
  have H := l.maj K e
  obtain ⟨b,hb⟩ := wrap_rate (fun i => (ha i).1) H (fun i => (p i).code) π speed
  obtain ⟨s,v,hv⟩ := bounded_family (region_family h H)
    (fun i => ShapePanel.clip (major K e (len i)) (p i))
    (fun i => wrap_ok _ _ (ok i)) b hb
  let a : Phase := ⟨K,e,s⟩
  obtain ⟨σ,hσ⟩ := phase_rate (ι:=Σ i, Vec (dim i)) (L:=fun z => len z.1)
    (C:=fun z => rationalVector z.2) a v 0
  refine ⟨a,σ,fun i => ⟨hs i,fun c => ?_⟩⟩
  obtain ⟨ho,hc⟩ := hv i (Truncate.bounded _ _) c
  exact ⟨ho,(Nat.add_le_add_left hc _).trans (hσ ⟨i,c⟩)⟩

theorem second_family (h : IsWellDescribedFamily len dim P) (p : ∀ i, Source (dim i))
    (ok : ∀ i q, Separates (P i) q ((p i).ask q).1)
    (π : Polynomial ℕ) (speed : ∀ i q, ((p i).ask q).2 ≤ π.eval (len i+rationalVector q))
    (x : ∀ i, Vec (dim i)) (hx : ∀ i, realVec (x i) ∈ P i)
    (hX : Rate len (fun i => rationalVector (x i))) :
    ∃ a : Phase, ∃ σ : Polynomial ℕ, ∀ i c,
      let z := second a (len i) (p i) (x i) c
      (∃ d w, z.1 = some (d,w) ∧
        Axis.Correct (Truncate.region (directions (P i)) 0) c (.finite d w)) ∧
      z.2 ≤ σ.eval (len i+rationalVector c) := by
  obtain ⟨A,b,s,v,hv⟩ := slice_family h p ok π speed x hx hX
  let a : Phase := ⟨A,b,s⟩
  obtain ⟨σ,hσ⟩ := phase_rate (ι:=Σ i, Vec (dim i)) (L:=fun z => len z.1)
    (C:=fun z => rationalVector z.2) a v 1
  refine ⟨a,σ,fun i c => ?_⟩
  obtain ⟨ho,hc⟩ := hv i c
  refine ⟨?_,(Nat.add_le_add_left hc _).trans (hσ ⟨i,c⟩)⟩
  change Solved _ _ (second a (len i) (p i) (x i) c).1 at ho
  cases he : (second a (len i) (p i) (x i) c).1 <;> rw [he] at ho
  case none => exact False.elim (Set.not_nonempty_iff_eq_empty.mpr ho (directions_nonempty _))
  case some y => exact ⟨y.1,y.2,rfl,ho⟩

end EllipsoidCut.Grid.Objective
