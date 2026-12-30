/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap07.section_7_5.ch7_sec7_5_theorem_7_26.PanelOutput

/-! Apply the previous truncation theorem and feed the resulting
feasibility decision to the level-section interface of the fifth batch. -/
namespace EllipsoidCut.Grid.ShapePanel
open EncodingSize FixedQuery Opaque
open DualLevel (Trial Closed)
variable {n : ℕ} {ι : Type*} {len dim : ι → ℕ} {P : ∀ i, Set (V (dim i))}

def unboundedSet (r : Parameters) (K d L : ℕ) (p : Source n) :=
  let H := major K d L
  let v := decideSet r L (clip H p)
  (v.1,(d+16)*(K+d+L+H+4)^2+v.2+3)

lemma unclip {T : Set (V n)} {H : ℕ} (hs : Truncate.Sufficient T H)
    {a : Answer n} (ha : Decides (Truncate.region T H) a) : Decides T a := by
  cases a with
  | yes x => exact ha.1
  | no => exact Set.not_nonempty_iff_eq_empty.mp fun h =>
      Set.not_nonempty_iff_eq_empty.mpr ha (hs.nonempty h)
  | stuck => exact ha

theorem all_sets (h : IsWellDescribedFamily len dim P) (p : ∀ i, Source (dim i))
    (ok : ∀ i q, Separates (P i) q ((p i).ask q).1) (π : Polynomial ℕ)
    (speed : ∀ i q, ((p i).ask q).2 ≤ π.eval (len i+rationalVector q)) :
    ∃ K d : ℕ, ∃ r : Parameters, ∃ σ : Polynomial ℕ, ∀ i,
      let v := unboundedSet r K d (len i) (p i)
      Decides (P i) v.1 ∧ (∀ x, v.1 = .yes x → rationalVector x ≤ v.2) ∧
      v.2 ≤ σ.eval (len i) := by
  obtain ⟨K,d,hs⟩ := Truncate.family_radius h
  obtain ⟨_,ha⟩ := (isWellDescribedFamily_iff _ _ _).mp h
  have l : Rate len len := Rate.small fun _ => le_rfl
  have H := l.maj K d
  have hr := Truncate.region_family h H
  obtain ⟨b,hb⟩ := wrap_rate (fun i => (ha i).1) H (fun i => (p i).code) π speed
  obtain ⟨r,v,hv⟩ := uniform hr (fun i => clip (major K d (len i)) (p i))
    (fun i => wrap_ok _ _ (ok i)) b hb
  have w := l.eval v
  have z := (((Rate.const len (K+d)).add l).add H).add (Rate.const len 4)
  obtain ⟨σ,hσ⟩ := (((Rate.const len (d+16)).mul (z.pow 2)).add w).add (Rate.const len 3)
  refine ⟨K,d,r,σ,fun i => ?_⟩
  obtain ⟨ht,hc⟩ := hv i (Truncate.bounded _ _)
  exact ⟨unclip (hs i) ht,fun x he => (paid _ _ _ he).trans
    ((Nat.le_add_left _ _).trans (Nat.le_add_right _ _)),
    (Nat.add_le_add_right (Nat.add_le_add_left hc _) _).trans (hσ i)⟩

def asTrial (z : Answer n × ℕ) : Trial n × ℕ :=
  match z.1 with
  | .yes x => (.hit x,z.2+2)
  | .no => (.vacant,z.2+2)
  | .stuck => (.pending (start n 0),z.2+2+initialCost n 0)

lemma asTrial_ok {T : Set (V n)} {z : Answer n × ℕ} {W : ℕ}
    (h : Decides T z.1 ∧ (∀ x, z.1 = .yes x → rationalVector x ≤ z.2) ∧ z.2 ≤ W) :
    DualLevel.Sound T (asTrial z).1 ∧ (∀ x, (asTrial z).1 = .hit x → rationalVector x ≤ (asTrial z).2) ∧
      (asTrial z).2 ≤ W+2 ∧ Closed (asTrial z).1 := by
  obtain ⟨y,t⟩ := z
  cases y with
  | stuck => exact False.elim h.1
  | no => exact ⟨h.1,fun _ e => by contradiction,Nat.add_le_add_right h.2.2 _,trivial⟩
  | yes x =>
    refine ⟨h.1,fun y e => ?_,Nat.add_le_add_right h.2.2 _,trivial⟩
    cases e
    exact (h.2.1 _ rfl).trans (Nat.le_add_right _ _)

end EllipsoidCut.Grid.ShapePanel
