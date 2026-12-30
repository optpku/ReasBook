/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap07.section_7_5.ch7_sec7_5_theorem_7_26.PanelLine

/-! Two uniform polynomials. The first bounds query lengths and charts
independently of callback speed. The second includes the actual calls. -/
namespace EllipsoidCut.Grid.ShapePanel
open EncodingSize FixedQuery
def depth (n H : ℕ) := iterations n (n+H) (2*H+n+4)
def askSize (n H : ℕ) := querySize n (n+H) (depth n H)
def searchBill (n H U : ℕ) := runCost n (n+H) (depth n H) 0 U+(n+1)*askSize n H
def prepare (n H : ℕ) := 32*(n+H+8)^2

structure Geometry (α : Polynomial ℕ) : Prop where
  line : ∀ H, lineLimit H ≤ α.eval (1+H)
  ask : ∀ n H, askSize n H ≤ α.eval (n+H)
  thin : ∀ {n H : ℕ} {P : Set (V (n+1))} {E : State (n+1)},
    Reduce.Hull P H → Reduce.Valid P (n+1+H) (2*H+(n+1)+4) (.thin E) →
    (∃ z, (extract E H).1 = some z ∧ Correct P (extract E H).2 z) ∧
    n+1+(extract E H).2 ≤ α.eval (n+1+H)

lemma depth_rate {ι : Type*} {L d H : ι → ℕ} (n : Rate L d) (h : Rate L H) :
    Rate L (fun i => depth (d i) (H i)) := by
  have a := Rate.const L 1
  have b := Rate.const L 2
  have f := Rate.const L 4
  exact (((f.mul n).mul (n.add a)).mul ((n.add h).add (((b.mul h).add n).add f))).add a

lemma line_rate {ι : Type*} {L H : ι → ℕ} (h : Rate L H) :
    Rate L (fun i => lineLimit (H i)) := by
  have a := Rate.const L 1
  have b := Rate.const L 2
  have c := Rate.const L 3
  have t := (h.add b).add ((b.mul h).add a)
  have w := ((h.add a).add (b.mul (t.add a))).add a
  obtain ⟨_,r⟩ := c.post w h
  exact ((b.mul (c.add w)).add c).add ((b.mul (c.add r)).add c)

theorem geometry : ∃ α, Geometry α := by
  obtain ⟨p,hp⟩ := extract_ok
  let L := fun i : ℕ × ℕ => i.1+i.2
  have n : Rate L Prod.fst := Rate.small fun _ => Nat.le_add_right _ _
  have h : Rate L Prod.snd := Rate.small fun _ => Nat.le_add_left _ _
  have w := n.store (n.add h) (depth_rate n h)
  obtain ⟨α,ha⟩ := ((line_rate h).add (n.mul w)).add (n.add (bound_rate p n w h))
  refine ⟨α,fun H => ?_,fun d H => ?_,?_⟩
  · exact le_trans (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)) (ha (1,H))
  · exact le_trans (le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _)) (ha (d,H))
  · intro k H P E hh hv
    obtain ⟨hc,hg,hd⟩ := hv
    obtain ⟨ho,ht⟩ := hp hh hc hg.pos le_rfl hd hg.encoding.1 hg.encoding.2
    exact ⟨ho,(Nat.add_le_add_left ht _).trans ((Nat.le_add_left _ _).trans (ha (k+1,H)))⟩

def Work (β : Polynomial ℕ) :=
  ∀ n H U, prepare n H+searchBill n H U+lineCost H U+4 ≤ β.eval (n+H+U)

lemma work : ∃ β, Work β := by
  let L := fun i : ℕ × ℕ × ℕ => i.1+i.2.1+i.2.2
  have n : Rate L (fun i => i.1) := Rate.small fun i => by unfold L; omega
  have h : Rate L (fun i => i.2.1) := Rate.small fun i => by unfold L; omega
  have u : Rate L (fun i => i.2.2) := Rate.small fun i => by unfold L; omega
  have t := depth_rate n h
  have q := n.mul (n.store (n.add h) t)
  have z := (n.loop (n.add h) t (Rate.const L 0) u).add ((n.add (Rate.const L 1)).mul q)
  have c := (Rate.const L 32).mul (((n.add h).add (Rate.const L 8)).pow 2)
  have g := Axis.one_rate Polynomial.X u (Rate.const L (rationalVector (n:=1) 0)) h
  obtain ⟨β,hβ⟩ := ((c.add z).add g).add (Rate.const L 4)
  exact ⟨β,fun n H U => hβ (n,H,U)⟩

end EllipsoidCut.Grid.ShapePanel
