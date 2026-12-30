/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_LayerCoverage

namespace FlatnessBits.LayerReturn
open BranchTape SystemReader LiftPath
open FrontierFinish (region)
open ResidualStorage (encode)
open LayerFeed (driver)
variable {n k : ℕ}

/-- The left exit carries a genuine restored point. The right exit
preserves every point and has no zero-dimensional entry left. -/
def Result (n : ℕ) (rs : Queue k) (y : Sum Bits Bits) : Prop :=
  match y with
  | .inl bits => ∃ z ∈ region rs, bits = PackedLeaf.tag z
  | .inr bits => bits = encode rs ∧ ∀ r ∈ rs, 0 < r.s.n ∧ r.s.n ≤ n

theorem scan (rs : Queue k) (hr : ∀ r ∈ rs, r.ready ∧ r.s.n ≤ n) :
    ∃ y t, QueueReturn.process k (encode rs) = some (y,t) ∧ Result n rs y ∧
      (QueueReturn.wire y).length < t ∧ t ≤ ReturnBound.rate k (encode rs).length := by
  have h : PackedLeaf.Valid k (encode rs) := ⟨rs,rfl⟩
  obtain ⟨a,u,t,ha,ht,hl,hb⟩ := QueueReturn.timed _ h
  obtain ⟨v,w,s,hv,hs,_⟩ := FrameCursor.scan_cost rs h
  obtain ⟨_,hf⟩ := FrontierFinish.certified k
  obtain ⟨z,j,hz,he,_⟩ := hf rs fun r hmem ↦ (hr r hmem).1
  have ez := (Prod.mk.inj (Option.some.inj (hv.symm.trans hz))).1
  have ea := (Prod.mk.inj (Option.some.inj (ha.symm.trans hs))).1
  subst v a
  refine ⟨_,t,ht,?_,hl,by unfold ReturnBound.rate; omega⟩
  cases z with
  | none => exact ⟨rfl,fun r hm ↦ ⟨he r hm,(hr r hm).2⟩⟩
  | some z => exact ⟨z,he,rfl⟩

theorem children (s : Input) (p : LiftPath.Path s.n k) (tail : Bits) (rs : Queue s.n)
    (hr : ∀ r ∈ rs, r.ready ∧ r.s.n ≤ n) :
    let xs := ResidualPath.encode p ++ tail
    let ys := rs.map (PathJoin.attach p)
    let l := (encode ys).length
    ∃ y t, @ReturnControl.batch driver k s xs ⟨p,tail,rfl⟩ rs = some (y,t) ∧
      Result n ys y ∧ (QueueReturn.wire y).length < t ∧
      t ≤ 32*l+17+ReturnBound.rate k l := by
  intro xs ys l
  have hy : ∀ r ∈ ys, r.ready ∧ r.s.n ≤ n := by
    intro r h
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp h
    exact hr v hv
  obtain ⟨y,t,ht,ha,hl,hb⟩ := scan ys hy
  let a := PlainFrontier.send k s xs ⟨p,tail,rfl⟩ rs
  obtain ⟨he,hu⟩ := PlainFrontier.sent s p tail rs
  change a.1 = encode ys at he
  change a.2 ≤ 32*a.1.length+17 at hu
  rw [he] at hu
  refine ⟨y,a.2+t,?_,ha,hl.trans_le (Nat.le_add_left _ _),Nat.add_le_add hu hb⟩
  change ReturnBound.batch k a = _
  rw [ReturnBound.batch,he,ht]
  rfl

theorem direction (s : Input) (p : LiftPath.Path s.n k) (tail : Bits) (d : Fin s.n → ℤ)
    (rs : Queue s.n) (w : ℕ) (hw : LayerFeed.project s d = some (rs, w))
    (hr : ∀ r ∈ rs, r.ready ∧ r.s.n ≤ n) :
    let xs := ResidualPath.encode p ++ tail
    let ys := rs.map (PathJoin.attach p)
    let l := (encode ys).length
    ∃ y t, @ReturnControl.direction driver k s xs ⟨p,tail,rfl⟩ (vector d) = some (y,t) ∧
      Result n ys y ∧ (vector d).length + w + (QueueReturn.wire y).length < t ∧
      t ≤ 2*(vector d).length+2+w+(32*l+17+ReturnBound.rate k l) := by
  intro xs ys l
  obtain ⟨u,hu,hb⟩ := CertificateReader.body d
  rw [← CompactSigned.int_eq] at hu
  have hl := PlainDirection.read_cost hu
  obtain ⟨y,v,hv,ha,hs,hc⟩ := children s p tail rs hr
  change v ≤ 32*l+17+ReturnBound.rate k l at hc
  refine ⟨y,u+2+w+v,?_,ha,by omega,by omega⟩
  simp only [ReturnControl.direction,hu,Option.bind_eq_bind,Option.bind_some,TagReader.end_test,
    ↓reduceIte]
  change @ReturnControl.expand driver s d = some (rs,w) at hw
  rw [hw,Option.bind_some]
  dsimp only [xs]
  rw [hv]
  rfl

end FlatnessBits.LayerReturn
