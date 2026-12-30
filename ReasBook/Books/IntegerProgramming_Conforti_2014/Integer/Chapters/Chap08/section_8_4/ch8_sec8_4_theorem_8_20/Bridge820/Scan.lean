/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap08.section_8_4.ch8_sec8_4_theorem_8_20.Bridge820.Input
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap08.section_8_4.ch8_sec8_4_theorem_8_20.SearchDecode.Search

namespace CuttingStockProblem.Cells820.Bridge820
open BitRun Control
abbrev Result := SearchDecode.Result

def lookup (m : ℕ) (d : Deck) (q : RawJob) :=
  let a := count q.1
  let b := residual m q.2
  let i := push b.1 a.1
  let e := fetch i.1 d
  (e.1,a.2+b.2+i.2+e.2+1)

def ask (m : ℕ) (x : Word) (d : Deck) (q : RawJob) (B : ℕ) :
    Option (Option BitRun.Rows × ℕ × ℕ × ℕ × ℕ) := do
  let src := direct x q B.bits
  let msg := Packing.send src.out
  let e := lookup m d q
  let b := count msg.out
  let f := deadline b.1 e.1.terms
  let (out,k) ← FlatnessBits.run e.1.code msg.out f.1
  let y := SearchDecode.decode src.out out
  let a ← y.out
  return (a,k,e.2+b.2+f.2+4,src.steps+msg.steps+1,y.steps)

def scan (m : ℕ) (x : Word) (d : Deck) (B : ℕ) : List RawJob → Result
  | [] => some (none,⟨⟨0,0⟩,1⟩,0,0)
  | q::qs => do
    let (ans,k,w,i,j) ← ask m x d q B
    let s : Bill := ⟨⟨1,k⟩,w+2⟩
    match ans with
    | some t => return (some t,s,i,j)
    | none =>
      let (v,t,u,r) ← scan m x d B qs
      return (v,s.plus t,i+u,j+r)

variable {m : ℕ} (p : CuttingStockProblem m) (bank : Bank m)

lemma lookup_job (d : Deck) (q : Job p) :
    lookup m d (job p q) = dispatch p d q := by
  simp only [lookup,dispatch,job,count_eq,List.length_map]

lemma ask_le (q : Job p) (B : ℕ) {a k w i j}
    (h : SearchDecode.invoke p bank q B = some (a,k,w,i,j)) :
    ∃ u, ask m (input p) (deck bank) (job p q) B = some (a,k,w,u,j) ∧ u ≤ i := by
  simp only [ask,SearchDecode.invoke,lookup_job,direct_eq,Packing.prepare_eq,saved] at h ⊢
  generalize FlatnessBits.run _ _ _ = z at h ⊢
  cases z with
  | none => contradiction
  | some z =>
    obtain ⟨out,t⟩ := z
    cases hx : (SearchDecode.decode (Packing.source p q B) out).out with
    | none => simp [hx] at h
    | some rows =>
      simp [hx] at h
      obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := h
      refine ⟨(direct (input p) (job p q) B.bits).steps +
        (Packing.send (Packing.source p q B)).steps + 1,?_,?_⟩
      · simp [hx]
      · omega

theorem scan_le (l : List (Job p)) (B : ℕ) {a s k r}
    (h : SearchDecode.probe p bank B l = some (a,s,k,r)) :
    ∃ u, scan m (input p) (deck bank) B (l.map (job p)) = some (a,s,u,r) ∧ u ≤ k := by
  induction l generalizing a s k r with
  | nil => exact ⟨k,h,le_rfl⟩
  | cons q qs ih =>
    cases hx : SearchDecode.invoke p bank q B with
    | none => simp [SearchDecode.probe,hx] at h
    | some z =>
      obtain ⟨ans,i,w,v,j⟩ := z
      obtain ⟨u,hu,hv⟩ := ask_le p bank q B hx
      cases ans with
      | some t =>
        simp [SearchDecode.probe,hx] at h
        obtain ⟨rfl,rfl,rfl,rfl⟩ := h
        exact ⟨u,by simp [scan,hu],hv⟩
      | none =>
        cases hy : SearchDecode.probe p bank B qs with
        | none => simp [SearchDecode.probe,hx,hy] at h
        | some y =>
          obtain ⟨_,_,_,_⟩ := y
          obtain ⟨b,hb,hc⟩ := ih hy
          simp [SearchDecode.probe,hx,hy] at h
          obtain ⟨rfl,rfl,rfl,rfl⟩ := h
          exact ⟨u+b,by simp [scan,hu,hb],Nat.add_le_add hv hc⟩

end CuttingStockProblem.Cells820.Bridge820
