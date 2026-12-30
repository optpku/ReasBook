/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_PathSlice

/-! Keep the cursor at the path while decoding a queue packet. The saved
left stack is the tail returned by DirectHeader, with no new serialization. -/
namespace FlatnessBits.Retained
open LiftPath ResidualStorage MarkerQueue BranchTape
variable {k : ℕ}

def left (r : Residual k) (tail : Bits) :=
  ResidualPath.encode r.path ++ (ResidualFrame.pack r.ellipsoid ++ tail)

abbrev Raw (r : Residual k) :=
  {xs : Bits // ∃ tail : Bits, xs = ResidualPath.encode r.path ++ tail}

def saved (r : Residual k) (tail : Bits) : Raw r :=
  ⟨left r tail,_,rfl⟩

def read (k : ℕ) (xs : Bits) (h : MarkerPrefix.Starts k xs) :
    Option (Residual k × Bits × Bits × ℕ) := do
  let (s,ys,t) := DirectHeader.decode k xs h
  let (p,zs,u) ← DirectPath.parse s.n k ys
  let (e,tail,v) ← DirectPath.frame zs
  return (⟨s,e,p⟩,ys,tail,t+u+v)

theorem reads (r : Residual k) (tail : Bits) (h : MarkerPrefix.Starts k (record r ++ tail)) :
    read k (record r ++ tail) h =
    (DirectPath.read k (record r ++ tail) h).map (fun y ↦ (y.1,left r tail,y.2)) := by
  simp only [record,List.append_assoc] at h ⊢
  rw [read,DirectPath.read,DirectHeader.decode_eq,MarkerPrefix.decoded r.s _ r.path.dimension h]
  let ys := left r tail
  change (do
    let (p,zs,u) ← DirectPath.parse r.s.n k ys
    let (e,rest,v) ← DirectPath.frame zs
    return ((⟨r.s,e,p⟩ : Residual k),ys,rest,MarkerHeader.cost r.s+u+v)) = _
  rcases ha : DirectPath.parse r.s.n k ys with _ | ⟨p,zs,u⟩
  · simp only [ys,left] at ha
    simp only [ha,Option.bind_eq_bind,Option.bind_none,Option.map_none]
  · simp only [ys,left] at ha
    simp only [ha,Option.bind_eq_bind,Option.bind_some]
    rcases DirectPath.frame zs with _ | ⟨e,rest,v⟩ <;> rfl

def parse (p : Packet k) : Option (Residual k × Bits × Bits × ℕ) :=
  if h : p.val = [] then none else read k p.val (MarkerQueue.starts h)

theorem head {r : Residual k} {rs : Queue k} (hl : live (r::rs)) {t : ℕ}
    (h : MarkerQueue.parse (packet (r::rs) hl) = some (r,encode rs,t)) :
    parse (packet (r::rs) hl) = some (r,left r (encode rs),encode rs,t) := by
  have hn : (packet (r::rs) hl).val ≠ [] := ResidualStorage.nonempty r _
  rw [parse,dif_neg hn]
  rw [MarkerQueue.parse,dif_neg hn] at h
  exact (reads r (encode rs) (MarkerQueue.starts hn)).trans (congrArg (Option.map (fun y ↦ (y.1,left r (encode rs),y.2))) h)

theorem legal (p : Packet k) {r : Residual k} {ys tail : Bits} {i : ℕ}
    (h : parse p = some (r,ys,tail,i)) : Head r tail ∧ ys = left r tail := by
  obtain ⟨xs,rs,rfl,hl⟩ := p
  change parse (packet rs hl) = _ at h
  cases rs with
  | nil => contradiction
  | cons s ss =>
    obtain ⟨t,ht,_⟩ := MarkerQueue.head s ss hl
    rw [head hl ht] at h
    cases h
    exact ⟨⟨ss,rfl,hl⟩,rfl⟩

def retain {r : Residual k} {ys tail : Bits} (h : ys = left r tail) : Raw r :=
  ⟨ys,ResidualFrame.pack r.ellipsoid ++ tail,h⟩

end FlatnessBits.Retained
