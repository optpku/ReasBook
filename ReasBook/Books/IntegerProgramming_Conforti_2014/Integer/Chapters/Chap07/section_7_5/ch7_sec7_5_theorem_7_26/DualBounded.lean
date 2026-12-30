/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap07.section_7_5.ch7_sec7_5_theorem_7_26.DualPlanarFamily

/-! Reduction to three bounded feasibility problems in one fewer variable,
without a lineality basis. The cap and ellipsoid parameters are uniform. -/
namespace EllipsoidCut.Grid.DualLevel
open EncodingSize FixedQuery Support
open Opaque (wrap wrap_ok wrap_rate)
open Truncate (region Sufficient)
open scoped Matrix
variable {ι : Type*} {dim len : ι → ℕ} {P : ∀ i, Set (V (dim i+1))} {n : ℕ}

def bound (K d L : ℕ) := major K d L

def inspect (r : Parameters) (K d L : ℕ) (p : Opaque.Source n) :=
  let H := bound K d L
  let z := Reduce.locate r L (wrap H p.code)
  let w := (d+16)*(K+d+L+H+4)^2+z.2+3
  match z.1 with
  | .found y => (Trial.hit y,w+rationalVector y)
  | .impossible => (.vacant,w)
  | .thin E => (.pending E,w)

def Detail (T : Set (V n)) (r : Parameters) (H L : ℕ) : Trial n → Prop
  | .pending E =>
    interior (Truncate.region T H) = ∅ ∧
    Reduce.Valid (Truncate.region T H) (n+r.vertex n L) (Reduce.Precision r n L) (.thin E)
  | _ => True

lemma paid_loop (p : Callback.Code n) (T k t : ℕ) (E : State n) {y : Vec n}
    (h : (Reduce.loop p T k t E).1 = .found y) :
    rationalVector y ≤ (Reduce.loop p T k t E).2 := by
  induction k generalizing E t with
  | zero => contradiction
  | succ k ih =>
    simp only [Reduce.loop] at h ⊢
    cases e : (p.run E.c).1 <;> rw [e] at h <;> try contradiction
    case inside =>
      cases h
      exact Nat.le_add_left _ _
    case cut a b =>
      dsimp only at h ⊢
      split at h <;> rename_i ha
      · contradiction
      · rw [if_neg ha]
        exact (ih _ _ h).trans (Nat.le_add_left _ _)

lemma paid_locate (r : Parameters) (L : ℕ) (p : Callback.Code n) {y : Vec n}
    (he : (Reduce.locate r L p).1 = .found y) :
    rationalVector y ≤ (Reduce.locate r L p).2 := by
  simp only [Reduce.locate,Reduce.search] at he ⊢
  exact (paid_loop _ _ _ _ _ he).trans
    ((Nat.le_add_left _ _).trans (Nat.le_add_left _ _))

lemma inspect_ok (r : Parameters) (K d L : ℕ) (p : Opaque.Source n) {T : Set (V n)} {W : ℕ}
    (hs : Sufficient T (bound K d L))
    (ha : let z := Reduce.locate r L (wrap (bound K d L) p.code)
          Reduce.Valid (Truncate.region T (bound K d L)) (n+r.vertex n L) (Reduce.Precision r n L) z.1 ∧
          (∀ E, z.1 = .thin E → interior (Truncate.region T (bound K d L)) = ∅) ∧ z.2 ≤ W) :
    let t := inspect r K d L p
    Sound T t.1 ∧ (∀ y, t.1 = .hit y → rationalVector y ≤ t.2) ∧
      Detail T r (bound K d L) L t.1 ∧
      t.2 ≤ (d+16)*(K+d+L+bound K d L+4)^2+W+3+W := by
  obtain ⟨hv,he,hw⟩ := ha
  simp only [inspect]
  cases e : (Reduce.locate r L (wrap (bound K d L) p.code)).1 <;> rw [e] at hv
  case found y =>
    refine ⟨hv.1,fun x hx => ?_,trivial,?_⟩
    · cases hx
      exact Nat.le_add_left _ _
    · exact Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add_left hw _) _)
        ((paid_locate _ _ _ e).trans hw)
  case impossible =>
    refine ⟨?_,fun _ h => by contradiction,trivial,?_⟩
    · exact Set.not_nonempty_iff_eq_empty.mp (fun h => (hs.nonempty h).ne_empty hv)
    · exact (Nat.add_le_add_right (Nat.add_le_add_left hw _) _).trans (Nat.le_add_right _ _)
  case thin E =>
    refine ⟨trivial,fun _ h => by contradiction,⟨he E e,hv⟩,?_⟩
    exact (Nat.add_le_add_right (Nat.add_le_add_left hw _) _).trans (Nat.le_add_right _ _)

end EllipsoidCut.Grid.DualLevel
