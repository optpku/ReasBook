/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap08.section_8_4.ch8_sec8_4_theorem_8_20.Writeback.Outputs

namespace CuttingStockProblem.Cells820.Writeback
open Binary BitRun

/-- Extract a magnitude from the prefix-free stream. Used only on certified
nonnegative integer solutions. Malformed strings have no correctness claim. -/
def magnitude : Word → Work (Word × Word)
  | true::b::xs => do
    let t ← magnitude xs
    return (b::t.1,t.2)
  | false::xs => pure ([],xs)
  | _ => pure ([],[])

def unsigned : Word → Work (Word × Word)
  | _::xs => magnitude xs
  | [] => pure ([],[])

/-- Read a row of residual coordinates using the list of widths as a ruler. -/
def coordinates : Vec → Word → Work (Vec × Word)
  | [], xs => pure ([],xs)
  | _::ws, xs => do
    let x ← unsigned xs
    let t ← coordinates ws x.2
    return (x.1::t.1,t.2)

/-- The number of extra rolls is given in unary, even in dimension zero. -/
def residual (widths : Vec) : Word → Word → Work BitRun.Rows
  | [], _ => pure []
  | _::ks, xs => do
    let v ← coordinates widths xs
    let t ← residual widths ks v.2
    return (([true],v.1)::t)

/-- Read one count per pattern, then the residual coordinates. -/
def collectRows (widths : Vec) (ks : Word) : List Vec → Word → Work BitRun.Rows
  | [], xs => residual widths ks xs
  | v::vs, xs => do
    let c ← unsigned xs
    let t ← collectRows widths ks vs c.2
    return ((c.1,v)::t)

/-- Starts with the actual successful output (including its success flag).
The job supplies pattern bits and a unary list of extra roll slots. -/
def fromWire (clock : Word) (widths : Vec) (ks : Word) (vs : List Vec) :
    Word → Work Word
  | false::xs => do
    let rs ← collectRows widths ks vs xs
    writeRows clock rs
  | _ => pure []

def packet (n : ℕ) := FlatnessBits.integer (n : ℤ)
def block (l : List ℕ) := l.flatMap packet
def rowBlock (v : List ℕ) := v.map Nat.bits

lemma value_bits (n : ℕ) : value n.bits = n := by
  induction n using Nat.binaryRec' with
  | zero => rfl
  | bit b n h ih =>
    rw [Nat.bits_append_bit n b h]
    cases b <;> simp [value,ih,Nat.bit]; omega

lemma magnitude_spec (n : ℕ) (tail : Word) :
    magnitude (FlatnessBits.natural n ++ tail) = ⟨(n.bits,tail),1+2*n.bits.length⟩ := by
  unfold FlatnessBits.natural
  induction n.bits with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.flatMap_cons,List.cons_append,List.nil_append,magnitude,ih,List.length_cons]
    congr 1

lemma unsigned_spec (n : ℕ) (tail : Word) :
    unsigned (packet n ++ tail) = ⟨(n.bits,tail),1+2*n.bits.length⟩ := by
  simp only [packet,FlatnessBits.integer,Int.natAbs_natCast,List.cons_append,unsigned]
  exact magnitude_spec n tail

def readCost (w : ℕ) := 4+2*w

lemma coordinates_spec (widths : Vec) (v : List ℕ) (tail : Word)
    (h : widths.length = v.length) (w : ℕ) (hb : ∀ x ∈ v, x < 2^w) :
    let r := coordinates widths (block v ++ tail)
    r.out = (rowBlock v,tail) ∧ r.steps ≤ 1 + v.length * readCost w := by
  induction v generalizing widths with
  | nil => cases widths with
    | nil => exact ⟨rfl,by simp [coordinates]⟩
    | cons => simp at h
  | cons x v ih =>
    cases widths with
    | nil => simp at h
    | cons u us =>
      have cx := Nat.size_le.mpr (hb x (by simp))
      rw [← Nat.size_eq_bits_len] at cx
      have ht := ih us (by simpa using h) (fun y hy => hb y (by simp [hy]))
      dsimp only at ht
      rw [show block (x::v) ++ tail = packet x ++ (block v ++ tail) from
        List.append_assoc ..,coordinates,unsigned_spec]
      simp only [bind_out,pure_out,ht.1,bind_steps,pure_steps,List.length_cons,Nat.succ_mul]
      exact ⟨rfl,by unfold readCost at *; omega⟩

def extraRows (zs : List (List ℕ)) : BitRun.Rows := zs.map fun v => ([true],rowBlock v)
def ordinary (vs : List (ℕ × List ℕ)) : BitRun.Rows :=
  vs.map fun r => (r.1.bits,rowBlock r.2)
def patterns (vs : List (ℕ × List ℕ)) := vs.map fun r => rowBlock r.2

def rowCost (m w : ℕ) := (m+1) * readCost w

lemma residual_spec (widths : Vec) (zs : List (List ℕ)) (w : ℕ)
    (h : ∀ z ∈ zs, widths.length = z.length ∧ ∀ x ∈ z, x < 2^w) :
    let r := residual widths (List.replicate zs.length false) (block zs.flatten)
    r.out = extraRows zs ∧ r.steps ≤ 1 + zs.length * rowCost widths.length w := by
  induction zs with
  | nil => exact ⟨rfl,by simp [residual]⟩
  | cons z zs ih =>
    obtain ⟨hl,hb⟩ := h z (by simp)
    have hv := coordinates_spec widths z (block zs.flatten) hl w hb
    have hr := ih fun y hy => h y (by simp [hy])
    dsimp only at hv hr
    rw [List.length_cons,List.replicate_succ,List.flatten_cons,
      show block (z ++ zs.flatten) = block z ++ block zs.flatten from List.flatMap_append,
      residual]
    simp only [bind_out,pure_out,hv.1,hr.1,bind_steps,pure_steps,Nat.succ_mul]
    rw [← hl] at hv
    refine ⟨rfl,?_⟩
    have e : rowCost widths.length w = widths.length * readCost w + (4+2*w) :=
      by rw [rowCost,Nat.succ_mul]; rfl
    omega

lemma collect_spec (widths : Vec) (vs : List (ℕ × List ℕ)) (zs : List (List ℕ))
    (w : ℕ) (hv : ∀ v ∈ vs, v.1 < 2^w)
    (hz : ∀ z ∈ zs, widths.length = z.length ∧ ∀ x ∈ z, x < 2^w) :
    let r := collectRows widths (List.replicate zs.length false) (patterns vs)
      (block (vs.map Prod.fst ++ zs.flatten))
    r.out = ordinary vs ++ extraRows zs ∧
      r.steps ≤ 1 + (vs.length + zs.length) * rowCost widths.length w := by
  induction vs with
  | nil => simpa [patterns,collectRows,ordinary] using residual_spec widths zs w hz
  | cons v vs ih =>
    have hc := Nat.size_le.mpr (hv v (by simp))
    rw [← Nat.size_eq_bits_len] at hc
    have hr := ih fun y hy => hv y (by simp [hy])
    dsimp only at hr
    rw [show patterns (v::vs) = rowBlock v.2 :: patterns vs from rfl,collectRows,
      show block ((v::vs).map Prod.fst ++ zs.flatten) =
        packet v.1 ++ block (vs.map Prod.fst ++ zs.flatten) from rfl,unsigned_spec]
    simp only [bind_out,pure_out,hr.1,bind_steps,pure_steps,List.length_cons,
      Nat.succ_add,Nat.succ_mul]
    have e : 4+2*w ≤ rowCost widths.length w :=
      Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
    exact ⟨rfl,by omega⟩

end CuttingStockProblem.Cells820.Writeback
