/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap08.section_8_4.ch8_sec8_4_theorem_8_20.Packing.Cost

namespace CuttingStockProblem.Cells820.Packing
open BitRun FlatnessBits

open Binary

/-- Turn a binary roll count into the traversal slots, paying for each copy. -/
def unroll : Word → Work Key
  | [] => pure []
  | b::bs => do
    let k ← unroll bs
    let t ← copyOnto k k
    return if b then ()::t else t

lemma unroll_bits (n : ℕ) :
    (unroll n.bits).out = key n ∧ (unroll n.bits).steps ≤ 6*n+1 := by
  induction n using Nat.binaryRec' with
  | zero => exact ⟨rfl,le_rfl⟩
  | bit b n h ih =>
    rw [Nat.bits_append_bit n b h]
    simp only [unroll,bind_out,bind_steps,pure_out,pure_steps,ih.1,copy_spec,copy_steps,key_length]
    constructor
    · cases b <;> simp [Nat.bit,key,two_mul,List.replicate_succ]
    · cases b
      · have hn : 0 < n := Nat.pos_of_ne_zero fun e => Bool.false_ne_true (h e)
        simp [Nat.bit]; omega
      · simp [Nat.bit]; omega

lemma trim_bits (x : Word) : (trim x).out = (value x).bits := by
  induction x with
  | nil => rfl
  | cons b x ih =>
    cases b
    · by_cases h : value x = 0
      · simp [trim,value,ih,h]
      · simp [trim,value,ih,List.isEmpty_eq_false_iff.mp (nonempty_bits (Nat.pos_of_ne_zero h)),Nat.bit0_bits _ h]
    · simp [trim,value,ih,Nat.add_comm 1,Nat.bit1_bits]

lemma normalize {n L : ℕ} {f : Fin n → ℕ} (hf : ∀ i, f i < 2^L) :
    (visit trim (BitRun.vector L f)).out = vec f := by
  simp only [visit_spec,BitRun.vector,List.map_ofFn,Function.comp_def,trim_bits,value_word _ _ (hf _),vec]

def readPattern (bs : Word) : Work Vec := do visit trim (← parseVec bs).1

/-- Prefix a budget, slot count and pattern records to the original
problem input. The driver needs no dimension or field width argument. -/
def records {m : ℕ} (p : CuttingStockProblem m) (q : Job p) :=
  q.1.map fun s => BitRun.pack [] (BitRun.vector p.fieldBits s.val)

def packet {m : ℕ} (p : CuttingStockProblem m) (q : Job p) (B : ℕ) :=
  frame (frame (BitRun.pack (BitRun.input p) (records p q)) q.2.bits) B.bits

def readSource (bits : Word) : Work Source := do
  let b ← parseWord bits
  let h ← parseWord b.2
  let a ← parseVec h.2
  let w ← parseWord a.2
  let v ← parseVec w.2
  let d ← parseVec v.2
  let ps ← visit readPattern a.1
  let ks ← unroll h.1
  let ws ← visit trim v.1
  let ds ← visit trim d.1
  let sw ← trim w.1
  return ⟨ws,sw,ds,ps,ks,b.1⟩

def deliver (bits : Word) : Work Bits := do send (← readSource bits)

variable {m : ℕ} (p : CuttingStockProblem m) (q : Job p) (B : ℕ)

lemma patterns_eq : (visit readPattern (records p q)).out = q.1.map fun s => vec s.val := by
  rw [visit_spec,records,List.map_map]
  apply List.map_congr_left
  intro s _
  simp only [Function.comp_def,readPattern,bind_out,parseVec_spec]
  exact normalize (fun i => (p.roll_le s i).trans_lt p.field_fits)

lemma read_eq : (readSource (packet p q B)).out = source p q B := by
  have hw (i : Fin m) : p.width i < 2^p.fieldBits :=
    (p.width_le_stockWidth i).trans_lt (fieldW p)
  simp only [readSource,packet,BitRun.input,bind_out,pure_out,parseWord_spec,parseVec_spec,
    patterns_eq,(unroll_bits _).1,ws,ds,stock,normalize hw,normalize (fieldD p),trim_bits,
    value_word _ _ (fieldW p),source]

theorem deliver_eq : (deliver (packet p q B)).out = payload p q B := by
  rw [deliver,bind_out,read_eq,send_eq]

end CuttingStockProblem.Cells820.Packing
