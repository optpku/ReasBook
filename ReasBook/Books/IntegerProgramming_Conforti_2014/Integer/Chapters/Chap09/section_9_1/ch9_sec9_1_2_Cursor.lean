/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_FieldReader
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_QueueUnpack

/- Run the delimiter reader without measuring the suffix to set a fuel value.
The three-instruction blocks are justified against the existing machine on every input. -/
namespace FlatnessBits.Cursor
open ReadDigits

def scan : Bits → Bits → ℕ → Option (Bits × Bits × ℕ)
  | [], _, _ => none
  | [true], _, _ => none
  | false::ys, acc, t => some (acc.reverse,ys,t+2)
  | true::b::ys, acc, t => scan ys (b::acc) (t+3)

theorem exact_trace (xs acc : Bits) (t f : ℕ) (hf : 2*xs.length ≤ f) :
    scan xs acc t = (trace code f ⟨3,xs,[],acc⟩).map (fun z ↦ (z.1,z.2.1,t+z.2.2)) := by
  induction xs, acc, t using scan.induct generalizing f with
  | case1 =>
    match f with
    | 0 | 1 | _+2 => rfl
  | case2 =>
    match f with
    | 0 | 1 | 2 | _+3 => rfl
  | case3 ys acc t =>
    have : 2 ≤ f := by simp only [List.length_cons] at hf; omega
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le this
    rw [Nat.add_comm 2]
    rfl
  | case4 b ys acc t ih =>
    simp only [List.length_cons] at hf
    obtain ⟨j,rfl⟩ : ∃ j, f = j+3 := ⟨f-3,by omega⟩
    rw [scan,ih j (by omega)]
    let inc (v : Option (Bits × Bits × ℕ)) := do
      let (a,x,c) ← v
      return (a,x,c+1)
    have step : trace code (j+3) ⟨3,true::b::ys,[],acc⟩ =
        inc (inc (inc (trace code j ⟨3,ys,[],b::acc⟩))) := by cases b <;> rfl
    rw [step]
    cases trace code j ⟨3,ys,[],b::acc⟩ with
    | none => rfl
    | some z =>
      obtain ⟨bs,xs,v⟩ := z
      simp [inc]
      omega

def payload (xs : Bits) := scan xs [] 0

theorem same (xs : Bits) : payload xs = QueueUnpack.payload xs := by
  rw [payload,exact_trace xs [] 0 (2*xs.length) le_rfl,QueueUnpack.payload]
  cases trace code (2*xs.length) ⟨3,xs,[],[]⟩ <;> simp

def read : ReadSystem.Parser WordReduce.Fields := fun xs ↦ do
  let (x,t) ← OperandRead.load FieldReader.top xs
  let (y,u) ← OperandRead.load FieldReader.bottom xs
  let ([s],ys,r) ← trace FieldReader.signCode 3 ⟨0,xs,[],[]⟩ | none
  let (zs,v) ← (payload ys).map Prod.snd
  let (rest,w) ← (payload zs).map Prod.snd
  return (⟨s,x,y⟩,rest,t+u+r+v+w)

theorem read_eq : read = FieldReader.read := by
  have e : payload = QueueUnpack.payload := funext same
  unfold read
  rw [e]
  rfl

end FlatnessBits.Cursor
