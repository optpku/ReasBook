/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap08.section_8_4.ch8_sec8_4_theorem_8_20.Combined.Stream
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap08.section_8_4.ch8_sec8_4_theorem_8_20.Packing.Feed

namespace CuttingStockProblem.Cells820.Combined.Packed
open Control
variable {m : ℕ} (p : CuttingStockProblem m) (d : Deck)

/-- The job is held as a list of fixed-width patterns and a binary count.
The solver consumes the relayed stream, not the specification of its input. -/
def packet (q : Job p) (B : ℕ) :=
  Packing.feed (BitRun.input p) (Packing.vectors p q) q.2.bits B.bits

def invoke (q : Job p) (B : ℕ) (bits : List Bool) : Option (Option p.Table × ℕ × ℕ) := do
  let e := dispatch p d q
  let b := count bits
  let f := deadline b.1 e.1.terms
  let (out,k) ← FlatnessBits.run e.1.code bits f.1
  let a ← parse p q B out
  return (a,k,e.2+b.2+f.2+4)

theorem invoke_eq (q : Job p) (B : ℕ) :
    invoke p d q B (packet p q B).out = launch p d B q := by
  rw [packet,Packing.feed_eq]
  rfl

abbrev Result := Option (Option p.Table × Bill × ℕ)

def probe (B : ℕ) : List (Job p) → Result p
  | [] => some (none,⟨⟨0,0⟩,1⟩,0)
  | q::qs => do
    let msg := packet p q B
    let (ans,k,w) ← invoke p d q B msg.out
    let s : Bill := ⟨⟨1,k⟩,w+2⟩
    match ans with
    | some t => return (some t,s,msg.steps)
    | none =>
      let (v,t,u) ← probe B qs
      return (v,s.plus t,msg.steps+u)

def Tracks (r : Result p) (a : Option p.Table) (s : Bill) : Prop :=
  ∃ k, r = some (a,s,k) ∧ k ≤ s.solver.calls * Fast820.limit p 2048000 7

theorem probe_spec (B : ℕ) (hb : B ≤ goal p) (l : List (Job p))
    (hf : ∀ q ∈ l, Transfer.Fits p q) {a s}
    (h : Control.scan p d B l = some (a,s)) : Tracks p (probe p d B l) a s := by
  induction l generalizing a s with
  | nil =>
    simp [Control.scan] at h
    obtain ⟨rfl,rfl⟩ := h
    exact ⟨0,rfl,Nat.zero_le _⟩
  | cons q qs ih =>
    obtain ⟨hd,he⟩ := hf q (by simp)
    have hk : (packet p q B).steps ≤ Fast820.limit p 2048000 7 :=
      (Packing.feed_uniform p q B hd he hb).2.1
    cases hx : launch p d B q with
    | none => simp [Control.scan,hx] at h
    | some x =>
      obtain ⟨(_|t),i,w⟩ := x
      · cases hy : Control.scan p d B qs with
        | none => simp [Control.scan,hx,hy] at h
        | some y =>
          obtain ⟨v,r⟩ := y
          obtain ⟨k,hr,hk'⟩ := ih (fun j hj => hf j (List.mem_cons_of_mem _ hj)) hy
          simp [Control.scan,hx,hy] at h
          obtain ⟨rfl,rfl⟩ := h
          refine ⟨(packet p q B).steps+k,by simp [probe,invoke_eq,hx,hr],?_⟩
          simp only [Bill.plus,Stats.plus,Nat.add_mul,Nat.one_mul]
          exact Nat.add_le_add hk hk'
      · simp [Control.scan,hx] at h
        obtain ⟨rfl,rfl⟩ := h
        exact ⟨(packet p q B).steps,by simp [probe,invoke_eq,hx],by simpa using hk⟩

end CuttingStockProblem.Cells820.Combined.Packed
