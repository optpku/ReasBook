/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap08.section_8_4.ch8_sec8_4_theorem_8_20.Bridge820.Scan

namespace CuttingStockProblem.Cells820.Bridge820
open BitRun Control

def loop (m : ℕ) (x : Word) (d : Deck) (l : List RawJob) : ℕ → ℕ → ℕ → Result
  | 0,_,hi => do
    let (a,s,k,r) ← scan m x d hi l
    return (a,s.tick 3,k,r)
  | n+1,lo,hi => do
    let h := half lo hi
    let (a,s,k,r) ← scan m x d h.1 l
    match a with
    | some _ =>
      let (u,t,j,y) ← loop m x d l n lo h.1
      return (u,(s.plus t).tick (h.2+3),k+j,r+y)
    | none =>
      let v := advance h.1
      let (u,t,j,y) ← loop m x d l n v.1 hi
      return (u,(s.plus t).tick (h.2+v.2+3),k+j,r+y)

def search (m : ℕ) (x : Word) (d : Deck) (l : List RawJob) (needs : List ℕ) : Result := do
  let g := Control.total needs
  let n := Control.depth g.1
  let (a,s,k,r) ← loop m x d l n.1 0 g.1
  return (a,s.tick (g.2+n.2+3),k,r)

variable {m : ℕ} (p : CuttingStockProblem m) (bank : Bank m) (l : List (Job p))

theorem loop_le (n lo hi : ℕ) {a s k r}
    (h : SearchDecode.route p bank l n lo hi = some (a,s,k,r)) :
    ∃ u, loop m (input p) (deck bank) (l.map (job p)) n lo hi = some (a,s,u,r) ∧ u ≤ k := by
  induction n generalizing lo hi a s k r with
  | zero =>
    cases hx : SearchDecode.probe p bank hi l with
    | none => simp [SearchDecode.route,hx] at h
    | some z =>
      obtain ⟨_,_,_,_⟩ := z
      obtain ⟨b,hb,hl⟩ := scan_le p bank l hi hx
      simp [SearchDecode.route,hx] at h
      obtain ⟨rfl,rfl,rfl,rfl⟩ := h
      exact ⟨b,by simp [loop,hb],hl⟩
  | succ n ih =>
    cases hx : SearchDecode.probe p bank (half lo hi).1 l with
    | none => simp [SearchDecode.route,hx] at h
    | some z =>
      obtain ⟨ans,_,_,_⟩ := z
      obtain ⟨b,hb,hl⟩ := scan_le p bank l _ hx
      cases ans with
      | some t =>
        cases hy : SearchDecode.route p bank l n lo (half lo hi).1 with
        | none => simp [SearchDecode.route,hx,hy] at h
        | some y =>
          obtain ⟨_,_,_,_⟩ := y
          obtain ⟨c,hc,hm⟩ := ih _ _ hy
          simp [SearchDecode.route,hx,hy] at h
          obtain ⟨rfl,rfl,rfl,rfl⟩ := h
          exact ⟨b+c,by simp [loop,hb,hc],Nat.add_le_add hl hm⟩
      | none =>
        cases hy : SearchDecode.route p bank l n (advance (half lo hi).1).1 hi with
        | none => simp [SearchDecode.route,hx,hy] at h
        | some y =>
          obtain ⟨_,_,_,_⟩ := y
          obtain ⟨c,hc,hm⟩ := ih _ _ hy
          simp [SearchDecode.route,hx,hy] at h
          obtain ⟨rfl,rfl,rfl,rfl⟩ := h
          exact ⟨b+c,by simp [loop,hb,hc],Nat.add_le_add hl hm⟩

theorem search_le {a s k r}
    (h : SearchDecode.enact p bank l = some (a,s,k,r)) :
    ∃ u, search m (input p) (deck bank) (l.map (job p)) (List.ofFn p.demand) =
      some (a,s,u,r) ∧ u ≤ k := by
  let g := Control.total (List.ofFn p.demand)
  cases hx : SearchDecode.route p bank l (Control.depth g.1).1 0 g.1 with
  | none => unfold g at hx; simp [SearchDecode.enact,hx] at h
  | some y =>
    obtain ⟨_,_,_,_⟩ := y
    obtain ⟨u,hu,hk⟩ := loop_le p bank l _ _ _ hx
    unfold g at hx hu
    simp [SearchDecode.enact,hx] at h
    obtain ⟨rfl,rfl,rfl,rfl⟩ := h
    exact ⟨u,by simp [search,hu],hk⟩

end CuttingStockProblem.Cells820.Bridge820
