/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap07.section_7_5.ch7_sec7_5_theorem_7_26.PanelControl

/-! A single reduction either finishes with a certificate or returns
an actual affine equation for deletion of one coordinate. -/
namespace EllipsoidCut.Grid.ShapePanel
open EncodingSize FixedQuery Opaque Eliminate
variable {n H U S W : ℕ}

inductive Next (n : ℕ)
  | done (v : Answer (n+1))
  | lower (h : Chart n)

def Ready (P : Set (V (n+1))) (S W : ℕ) : Next n → Prop
  | .done v => Sound P W v
  | .lower h => h.Valid P ∧ size h ≤ S

def stage (H : ℕ) (p : Source (n+1)) : Next n × ℕ :=
  let z := Reduce.search (n+1+H) (2*H+(n+1)+4) p.code
  let w := prepare (n+1) H+z.2+4
  match z.1 with
  | .found x => (.done (.yes x),w)
  | .impossible => (.done .no,w)
  | .thin E =>
    let y := extract E H
    (match y.1 with
     | none => .done .stuck
     | some none => .done .no
     | some (some h) => .lower h,w+y.2)

theorem stage_ok {α β : Polynomial ℕ} (ha : Geometry α) (hb : Work β)
    (hn : 1 < n+1) {P : Set (V (n+1))} (hh : Reduce.Hull P H)
    (p : Source (n+1)) (ho : ∀ q, Separates P q (p.ask q).1)
    (hs : α.eval (n+1+H) ≤ S) (hw : β.eval (n+1+H+U) ≤ W)
    (hu : ∀ q, rationalVector q ≤ S → (p.ask q).2 ≤ U) :
    Ready P S W (stage H p).1 ∧ (stage H p).2 ≤ W+S := by
  have hp : P ⊆ ball 0 (2^(n+1+H)) := by
    obtain ⟨_,_,he,hv⟩ := hh
    exact outer he hv
  obtain ⟨hv,ht⟩ := Reduce.search_spec hn p.code ho (b:=2*H+(n+1)+4)
    (fun q hq => hu q (hq.trans ((ha.ask _ _).trans hs))) hp
  let z := Reduce.search (n+1+H) (2*H+(n+1)+4) p.code
  change z.2 ≤ searchBill (n+1) H U at ht
  have hW := (hb (n+1) H U).trans hw
  have he : prepare (n+1) H+z.2+4 ≤ W := by omega
  change Reduce.Valid P _ _ z.1 at hv
  simp only [stage]
  cases ez : (Reduce.search (n+1+H) (2*H+(n+1)+4) p.code).1 <;> change z.1 = _ at ez <;> rw [ez] at hv
  case impossible => exact ⟨hv,he.trans (Nat.le_add_right _ _)⟩
  case found x =>
    have hx : rationalVector x ≤ z.2 := by
      unfold z Reduce.search at ez ⊢
      exact (DualLevel.paid_loop _ _ _ _ _ ez).trans (Nat.le_add_left _ _)
    exact ⟨⟨hv,vec_height (by omega)⟩,he.trans (Nat.le_add_right _ _)⟩
  case thin E =>
    obtain ⟨⟨y,hy,hy'⟩,hc⟩ := ha.thin hh hv
    have hS := hc.trans hs
    have hcost := Nat.add_le_add he ((Nat.le_add_left _ _).trans hS)
    cases y with
    | none => simp only [hy]; exact ⟨hy',hcost⟩
    | some h =>
      simp only [hy]
      have hm := hy'.2
      exact ⟨⟨hy'.1,by unfold size; omega⟩,hcost⟩

end EllipsoidCut.Grid.ShapePanel
