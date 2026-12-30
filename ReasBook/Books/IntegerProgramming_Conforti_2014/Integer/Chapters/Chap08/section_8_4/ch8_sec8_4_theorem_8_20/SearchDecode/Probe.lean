/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap08.section_8_4.ch8_sec8_4_theorem_8_20.SearchDecode.Reply

namespace CuttingStockProblem.Cells820.SearchDecode
open Control Combined

abbrev Result := Option (Option BitRun.Rows × Bill × ℕ × ℕ)
variable {m : ℕ} (p : CuttingStockProblem m) (bank : Bank m)

/-- Prepare once and retain the source records for decoding. The last
two counters measure packing and parsing separately. The solver clock,
dispatch and handoffs remain in the old control bill. -/
def invoke (q : Job p) (B : ℕ) :
    Option (Option BitRun.Rows × ℕ × ℕ × ℕ × ℕ) := do
  let src := Packing.prepare (BitRun.input p) (Packing.vectors p q) q.2.bits B.bits
  let msg := Packing.send src.out
  let e := dispatch p (deck bank) q
  let b := count msg.out
  let f := deadline b.1 e.1.terms
  let (out,k) ← FlatnessBits.run e.1.code msg.out f.1
  let y := decode src.out out
  let a ← y.out
  return (a,k,e.2+b.2+f.2+4,src.steps+msg.steps+1,y.steps)

theorem invoke_spec (ok : Certified bank) (q : Job p) (B : ℕ)
    (hf : Transfer.Fits p q) (hb : B ≤ goal p) {a k w}
    (h : Packed.invoke p (deck bank) q B (Packed.packet p q B).out = some (a,k,w)) :
    ∃ r, invoke p bank q B =
      some (a.map (render p),k,w,(Packed.packet p q B).steps,r) ∧
      r ≤ unitCost m (digits p) := by
  obtain ⟨out,j,v,hr,hp,_,hd,hu⟩ := reply p q B _ (certified_for p bank ok q hf.1) hf hb
  have he := (dispatch_spec p bank q hf.1).1
  have hfuel : (deadline (payload p q B).length (selectKernel p bank q).terms).1 =
      (selectKernel p bank q).fuel (payload p q B).length :=
    (deadline_spec (sizePoly m) _ p.fieldBits
      (by rw [poly_size]; exact Transfer.payload_bound p hf hb) _).1
  rw [Packed.invoke_eq] at h
  simp [launch,count_eq,he,hfuel,hr,hp] at h
  obtain ⟨rfl,rfl,rfl⟩ := h
  refine ⟨_,?_,hu⟩
  simp [invoke,Packing.prepare_eq,Packing.send_eq,count_eq,he,hfuel,hr,hd,
    Packed.packet,Packing.feed]

/-- Commit to the first positive reply, charging all preceding negative
replies. Returning an empty list of rows differs from infeasibility. -/
def probe (B : ℕ) : List (Job p) → Result
  | [] => some (none,⟨⟨0,0⟩,1⟩,0,0)
  | q::qs => do
    let (ans,k,w,i,j) ← invoke p bank q B
    let s : Bill := ⟨⟨1,k⟩,w+2⟩
    match ans with
    | some t => return (some t,s,i,j)
    | none =>
      let (v,t,u,r) ← probe B qs
      return (v,s.plus t,i+u,j+r)

def Tracks (y : Result) (a : Option p.Table) (s : Bill) (k : ℕ) : Prop :=
  ∃ r, y = some (a.map (render p),s,k,r) ∧ r ≤ s.solver.calls * unitCost m (digits p)

theorem probe_spec (ok : Certified bank) (B : ℕ) (hb : B ≤ goal p) (l : List (Job p))
    (hf : ∀ q ∈ l, Transfer.Fits p q) {a s k}
    (h : Packed.probe p (deck bank) B l = some (a,s,k)) :
    Tracks p (probe p bank B l) a s k := by
  induction l generalizing a s k with
  | nil =>
    simp [Packed.probe] at h
    obtain ⟨rfl,rfl,rfl⟩ := h
    exact ⟨0,rfl,Nat.zero_le _⟩
  | cons q qs ih =>
    cases hx : Packed.invoke p (deck bank) q B (Packed.packet p q B).out with
    | none => simp [Packed.probe,hx] at h
    | some x =>
      obtain ⟨ans,i,w⟩ := x
      obtain ⟨j,hj,hc⟩ := invoke_spec p bank ok q B (hf q (by simp)) hb hx
      cases ans with
      | none =>
        cases hy : Packed.probe p (deck bank) B qs with
        | none => simp [Packed.probe,hx,hy] at h
        | some y =>
          obtain ⟨v,t,u⟩ := y
          obtain ⟨r,hr,hu⟩ := ih (fun x ex => hf x (List.mem_cons_of_mem _ ex)) hy
          simp [Packed.probe,hx,hy] at h
          obtain ⟨rfl,rfl,rfl⟩ := h
          refine ⟨j+r,by simp [probe,hj,hr],?_⟩
          simp only [Bill.plus,Stats.plus,Nat.add_mul,Nat.one_mul]
          exact Nat.add_le_add hc hu
      | some t =>
        simp [Packed.probe,hx] at h
        obtain ⟨rfl,rfl,rfl⟩ := h
        exact ⟨j,by simp [probe,hj],by simpa using hc⟩

end CuttingStockProblem.Cells820.SearchDecode
