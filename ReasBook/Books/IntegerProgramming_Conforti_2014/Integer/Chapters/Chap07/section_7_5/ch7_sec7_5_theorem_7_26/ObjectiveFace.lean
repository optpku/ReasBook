/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap07.section_7_5.ch7_sec7_5_theorem_7_26.ObjectiveRounds

/-! One last feasibility call at the reconstructed value produces a
point of the optimal face, even if no relative interior is known. -/
namespace EllipsoidCut.Grid.Objective
open EncodingSize FixedQuery
open scoped Matrix
variable {n D : ℕ} {P : Set (V n)} {c : Vec n} {p : Test n}

abbrev Output (n : ℕ) := Option (Vec n × ℚ) × ℕ

def Solved (P : Set (V n)) (c : Vec n) : Option (Vec n × ℚ) → Prop
  | none => P = ∅
  | some (x,v) => Axis.Correct P c (.finite x v)

def finish (p : Test n) : Option ℚ → Output n
  | none => (none,1)
  | some t =>
    let z := p t
    let w := z.2+3
    match z.1 with
    | .yes x => (some (x,t),w+rationalVector x+rational t)
    | _ => (none,w)

def exactPoint (p : Test n) (D : ℕ) : Output n :=
  let a := value p D
  let z := finish p a.1
  (z.1,a.2+z.2)

lemma writes (p : Test n) (D : ℕ) {x : Vec n} {t : ℚ}
    (h : (exactPoint p D).1 = some (x,t)) :
    rationalVector x+rational t ≤ (exactPoint p D).2 := by
  simp only [exactPoint] at h ⊢
  cases e : (value p D).1 <;> rw [e] at h
  · contradiction
  case some y =>
    simp only [finish] at h ⊢
    cases he : (p y).1 <;> rw [he] at h <;> try contradiction
    cases h
    dsimp only
    omega

lemma finish_ok {t : ℚ} (ho : Valid P c p) (hm : Maximum P c D t) :
    Solved P c (finish p (some t)).1 := by
  have hz := ho t
  simp only [finish]
  cases e : (p t).1 <;> rw [e] at hz
  case yes x =>
    have he := le_antisymm (hm.upper _ hz.1) hz.2
    refine ⟨⟨hz.1,fun z h => (hm.upper z h).trans_eq he.symm⟩,?_⟩
    rw [← cast_dot] at he
    exact Rat.cast_injective he.symm
  case no => exact False.elim (Set.not_nonempty_iff_eq_empty.mpr hz hm.hit)
  case stuck => exact False.elim hz

lemma empty_finish (ho : Valid P c p) (he : P = ∅) (r : Option ℚ) :
    Solved P c (finish p r).1 := by
  cases r with
  | none => exact he
  | some t =>
    have hz := ho t
    simp only [finish]
    cases e : (p t).1 <;> rw [e] at hz
    case yes x => exact False.elim (Set.not_nonempty_iff_eq_empty.mpr he ⟨_,hz.1⟩)
    case no => exact he
    case stuck => exact False.elim hz

def bill (σ : Polynomial ℕ) (L D : ℕ) :=
  let W := σ.eval (L+Axis.resultBits D)
  valueBill D (σ.eval (L+widthAt D))+(W+3+W+Axis.resultBits D)

theorem exact_ok {H L : ℕ} (hh : Reduce.Hull P H) (ho : Valid P c p) (σ : Polynomial ℕ)
    (paid : ∀ t x, (p t).1 = .yes x → rationalVector x ≤ (p t).2)
    (speed : ∀ t, (p t).2 ≤ σ.eval (L+rational t)) :
    let d := digits (rationalVector c) H
    Solved P c (exactPoint p d).1 ∧ (exactPoint p d).2 ≤ bill σ L d := by
  let d := digits (rationalVector c) H
  obtain ⟨hr,hw,hc⟩ := value_spec p d (U:=σ.eval (L+widthAt d))
    (fun t ht => (speed t).trans (poly_mono σ (Nat.add_le_add_left ht _)))
  constructor
  · by_cases he : P.Nonempty
    · obtain ⟨x,hx⟩ := maximum hh he c
      have ez := hr.trans (exact_value ho hx)
      change Solved P c (finish p (value p d).1).1
      rw [ez]
      exact finish_ok ho hx
    exact empty_finish ho (Set.not_nonempty_iff_eq_empty.mp he) _
  refine Nat.add_le_add hc ?_
  change (finish p (value p d).1).2 ≤ _
  cases e : (value p d).1 with
  | none => simp only [finish]; omega
  | some y =>
    have ht := hw y e
    have hu := (speed y).trans (poly_mono σ (Nat.add_le_add_left ht L))
    simp only [finish]
    cases hy : (p y).1 with
    | yes x => exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_right hu _)
        ((paid _ _ hy).trans hu)) ht
    | _ => dsimp only; unfold d at hu; omega

end EllipsoidCut.Grid.Objective
