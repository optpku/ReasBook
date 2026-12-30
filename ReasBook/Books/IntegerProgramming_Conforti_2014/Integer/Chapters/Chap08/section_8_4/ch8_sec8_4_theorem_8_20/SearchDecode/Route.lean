/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap08.section_8_4.ch8_sec8_4_theorem_8_20.SearchDecode.Probe

namespace CuttingStockProblem.Cells820.SearchDecode
open Control Combined
variable {m : ℕ} (p : CuttingStockProblem m) (bank : Bank m) (l : List (Job p))

/-- Both branches charge the whole probe, including a positive table
discarded after comparison with the midpoint. -/
def route : ℕ → ℕ → ℕ → Result
  | 0,_,hi => do
    let (a,s,k,r) ← probe p bank hi l
    return (a,s.tick 3,k,r)
  | n+1,lo,hi => do
    let h := half lo hi
    let (a,s,k,r) ← probe p bank h.1 l
    match a with
    | some _ =>
      let (u,t,j,y) ← route n lo h.1
      return (u,(s.plus t).tick (h.2+3),k+j,r+y)
    | none =>
      let v := advance h.1
      let (u,t,j,y) ← route n v.1 hi
      return (u,(s.plus t).tick (h.2+v.2+3),k+j,r+y)

def enact : Result := do
  let g := Control.total (List.ofFn p.demand)
  let n := depth g.1
  let (a,s,k,r) ← route p bank l n.1 0 g.1
  return (a,s.tick (g.2+n.2+3),k,r)

theorem route_spec (ok : Certified bank) (hf : ∀ q ∈ l, Transfer.Fits p q)
    (n lo hi : ℕ) (hr : lo ≤ hi+1) (hu : hi ≤ goal p) (hg : hi < lo+2^n)
    {a s k} (hs : Packed.route p (deck bank) l n lo hi = some (a,s,k)) :
    Tracks p (route p bank l n lo hi) a s k := by
  induction n generalizing lo hi a s k with
  | zero =>
    cases ht : Packed.probe p (deck bank) hi l with
    | none => simp [Packed.route,ht] at hs
    | some r =>
      obtain ⟨z,t,i⟩ := r
      simp [Packed.route,ht] at hs
      obtain ⟨rfl,rfl,rfl⟩ := hs
      obtain ⟨j,hj,hb⟩ := probe_spec p bank ok hi hu l hf ht
      exact ⟨j,by simp [route,hj],hb⟩
  | succ n ih =>
    let b := (lo+hi)/2
    obtain ⟨hb,hbh,hg₁,hg₂⟩ := children n lo hi hr hg
    have hu' : b ≤ goal p := hbh.trans hu
    have hw := (power p).2.2
    have ht₂ : goal p+1 < 2^(digits p+1) := by rw [pow_succ]; have := small_one p; omega
    have hv : (half lo hi).1 = b := (half_spec lo hi (digits p+1) (by omega) (by omega)).1
    cases ht : Packed.probe p (deck bank) b l with
    | none => simp [Packed.route,hv,ht] at hs
    | some r =>
      obtain ⟨z,t,i⟩ := r
      obtain ⟨x,hx,cx⟩ := probe_spec p bank ok b hu' l hf ht
      cases z with
      | some _ =>
        cases he : Packed.route p (deck bank) l n lo b with
        | none => simp [Packed.route,hv,ht,he] at hs
        | some u =>
          obtain ⟨v,r,j⟩ := u
          simp [Packed.route,hv,ht,he] at hs
          obtain ⟨rfl,rfl,rfl⟩ := hs
          obtain ⟨y,hy,cy⟩ := ih lo b hb hu' hg₁ he
          refine ⟨x+y,by simp [route,hv,hx,hy],?_⟩
          simp only [Bill.tick,Bill.plus,Stats.plus,Nat.add_mul]
          exact Nat.add_le_add cx cy
      | none =>
        have ha := (advance_spec b (digits p) (by omega)).1
        cases he : Packed.route p (deck bank) l n (b+1) hi with
        | none => simp [Packed.route,hv,ht,ha,he] at hs
        | some u =>
          obtain ⟨v,r,j⟩ := u
          simp [Packed.route,hv,ht,ha,he] at hs
          obtain ⟨rfl,rfl,rfl⟩ := hs
          obtain ⟨y,hy,cy⟩ := ih (b+1) hi (by omega) hu hg₂ he
          refine ⟨x+y,by simp [route,hv,hx,ha,hy],?_⟩
          simp only [Bill.tick,Bill.plus,Stats.plus,Nat.add_mul]
          exact Nat.add_le_add cx cy

theorem enact_spec (ok : Certified bank) (hf : ∀ q ∈ l, Transfer.Fits p q)
    {a s k} (h : Packed.enact p (deck bank) l = some (a,s,k)) :
    Tracks p (enact p bank l) a s k := by
  have ht : (Control.total (List.ofFn p.demand)).1 = goal p :=
    (total_spec (List.ofFn p.demand) (digits p) (power p).2.2).1
  cases he : Packed.route p (deck bank) l ((goal p).log2+1) 0 (goal p) with
  | none => simp [Packed.enact,ht,depth_spec,he] at h
  | some u =>
    obtain ⟨v,r,j⟩ := u
    simp [Packed.enact,ht,depth_spec,he] at h
    obtain ⟨rfl,rfl,rfl⟩ := h
    obtain ⟨y,hy,cy⟩ := route_spec p bank l ok hf _ _ _ (Nat.zero_le _) le_rfl
      (by rw [Nat.zero_add]; exact Nat.lt_log2_self) he
    exact ⟨y,by simp [enact,ht,depth_spec,hy],cy⟩

theorem search_spec (ok : Certified bank) (L : p.Plan)
    {a s k} (h : Packed.enact p (deck bank) (Transfer.jobs p L) = some (a,s,k)) :
    Tracks p (enact p bank (Transfer.jobs p L)) a s k :=
  enact_spec p bank _ ok (fun _ hj => Transfer.fits p L hj) h

end CuttingStockProblem.Cells820.SearchDecode
