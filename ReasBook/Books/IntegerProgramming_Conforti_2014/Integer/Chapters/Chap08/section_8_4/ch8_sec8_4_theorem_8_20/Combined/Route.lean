/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap08.section_8_4.ch8_sec8_4_theorem_8_20.Combined.Packed

namespace CuttingStockProblem.Cells820.Combined.Packed
open Control
variable {m : ℕ} (p : CuttingStockProblem m) (d : Deck) (l : List (Job p))

def route : ℕ → ℕ → ℕ → Result p
  | 0,_,hi => do
    let (a,s,k) ← probe p d hi l
    return (a,s.tick 3,k)
  | n+1,lo,hi => do
    let h := half lo hi
    let (a,s,k) ← probe p d h.1 l
    match a with
    | some _ =>
      let (u,r,j) ← route n lo h.1
      return (u,(s.plus r).tick (h.2+3),k+j)
    | none =>
      let v := advance h.1
      let (u,r,j) ← route n v.1 hi
      return (u,(s.plus r).tick (h.2+v.2+3),k+j)

def enact : Result p := do
  let g := Control.total (List.ofFn p.demand)
  let n := depth g.1
  let (a,s,k) ← route p d l n.1 0 g.1
  return (a,s.tick (g.2+n.2+3),k)

theorem route_spec (hf : ∀ q ∈ l, Transfer.Fits p q)
    (n lo hi : ℕ) (hr : lo ≤ hi+1) (hu : hi ≤ goal p) (hg : hi < lo+2^n)
    {a : Option p.Table} {s : Bill} (hs : Control.loop p d l n lo hi = some (a,s)) :
    Tracks p (route p d l n lo hi) a s := by
  induction n generalizing lo hi a s with
  | zero =>
    cases ht : Control.scan p d hi l with
    | none => simp [Control.loop,ht] at hs
    | some r =>
      obtain ⟨z,t⟩ := r
      simp [Control.loop,ht] at hs
      obtain ⟨rfl,rfl⟩ := hs
      obtain ⟨k,hk,hb⟩ := probe_spec p d hi hu l hf ht
      exact ⟨k,by simp [route,hk],hb⟩
  | succ n ih =>
    let b := (lo+hi)/2
    obtain ⟨hb,hbh,hg₁,hg₂⟩ := children n lo hi hr hg
    have hu' : b ≤ goal p := hbh.trans hu
    have hw := (power p).2.2
    have ht₂ : goal p+1 < 2^(digits p+1) := by rw [pow_succ]; have := small_one p; omega
    have hv : (half lo hi).1 = b := (half_spec lo hi (digits p+1) (by omega) (by omega)).1
    cases ht : Control.scan p d b l with
    | none => simp [Control.loop,hv,ht] at hs
    | some r =>
      obtain ⟨z,t⟩ := r
      obtain ⟨k,hk,hk'⟩ := probe_spec p d b hu' l hf ht
      cases z with
      | some _ =>
        cases he : Control.loop p d l n lo b with
        | none => simp [Control.loop,hv,ht,he] at hs
        | some u =>
          obtain ⟨v,r⟩ := u
          simp [Control.loop,hv,ht,he] at hs
          obtain ⟨rfl,rfl⟩ := hs
          obtain ⟨j,hj,hj'⟩ := ih lo b hb hu' hg₁ he
          refine ⟨k+j,by simp [route,hv,hk,hj],?_⟩
          simp only [Bill.tick,Bill.plus,Stats.plus,Nat.add_mul]
          exact Nat.add_le_add hk' hj'
      | none =>
        have hx := (advance_spec b (digits p) (by omega)).1
        cases he : Control.loop p d l n (b+1) hi with
        | none => simp [Control.loop,hv,ht,hx,he] at hs
        | some u =>
          obtain ⟨v,r⟩ := u
          simp [Control.loop,hv,ht,hx,he] at hs
          obtain ⟨rfl,rfl⟩ := hs
          obtain ⟨j,hj,hj'⟩ := ih (b+1) hi (by omega) hu hg₂ he
          refine ⟨k+j,by simp [route,hv,hk,hx,hj],?_⟩
          simp only [Bill.tick,Bill.plus,Stats.plus,Nat.add_mul]
          exact Nat.add_le_add hk' hj'

theorem enact_spec (hf : ∀ q ∈ l, Transfer.Fits p q)
    {a s} (h : Control.execute p d (List.ofFn p.demand) l = some (a,s)) :
    Tracks p (enact p d l) a s := by
  have ht : (Control.total (List.ofFn p.demand)).1 = goal p :=
    (total_spec (List.ofFn p.demand) (digits p) (power p).2.2).1
  cases he : Control.loop p d l ((goal p).log2+1) 0 (goal p) with
  | none => simp [Control.execute,ht,depth_spec,he] at h
  | some u =>
    obtain ⟨v,r⟩ := u
    simp [Control.execute,ht,depth_spec,he] at h
    obtain ⟨rfl,rfl⟩ := h
    obtain ⟨k,hk,hb⟩ := route_spec p d l hf _ _ _ (Nat.zero_le _) le_rfl
      (by rw [Nat.zero_add]; exact Nat.lt_log2_self) he
    exact ⟨k,by simp [enact,ht,depth_spec,hk],hb⟩

end CuttingStockProblem.Cells820.Combined.Packed
