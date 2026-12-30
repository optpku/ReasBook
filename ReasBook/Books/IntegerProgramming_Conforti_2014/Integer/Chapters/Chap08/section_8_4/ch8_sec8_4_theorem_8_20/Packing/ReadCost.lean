/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap08.section_8_4.ch8_sec8_4_theorem_8_20.Packing.Input

namespace CuttingStockProblem.Cells820.Packing
open BitRun FlatnessBits


def vectorCost (m L : ℕ) := 2*(m*L)+4*m+1
def recordLength (m L : ℕ) := 2*(m*L)+2*m+1

variable {m : ℕ} (p : CuttingStockProblem m) (q : Job p) (B : ℕ)

lemma visits (L : ℕ) (v : Fin m → ℕ) :
    (visit trim (BitRun.vector L v)).steps = vectorCost m L := by
  simp [visit_steps,BitRun.vector,List.map_ofFn,Function.comp_def,trim_steps,
    CuttingStockProblem.Binary.word_length,vectorCost]
  ring

lemma rowRead (L : ℕ) (v : Fin m → ℕ) :
    (readPattern (BitRun.pack [] (BitRun.vector L v))).steps = 2*vectorCost m L+1 := by
  rw [readPattern,bind_steps,parseVec_spec,visits]
  simp [BitRun.vector,List.map_ofFn,Function.comp_def,CuttingStockProblem.Binary.word_length,vectorCost]; ring

lemma recordsRead : (visit readPattern (records p q)).steps =
    1+3*q.1.length + q.1.length*(2*vectorCost m p.fieldBits+1) := by
  simp [visit_steps,records,List.map_map,Function.comp_def,rowRead,List.map_const',List.sum_replicate]

lemma recordSize (L : ℕ) (v : Fin m → ℕ) :
    (BitRun.pack [] (BitRun.vector L v)).length = recordLength m L := by
  simp [pack_length,BitRun.vector,List.map_ofFn,Function.comp_def,CuttingStockProblem.Binary.word_length,recordLength]

lemma recordsSize : ((records p q).map List.length).sum =
    q.1.length * recordLength m p.fieldBits := by
  simp [records,List.map_map,Function.comp_def,recordSize,List.map_const',List.sum_replicate]

def readCost (m L n d e k : ℕ) :=
  (2*d+1)+(2*e+1)+(2*(n*recordLength m L)+4*n+1)+
    2*(2*L+1)+4*vectorCost m L+(1+3*n+n*(2*vectorCost m L+1))+k+12

lemma read_steps : (readSource (packet p q B)).steps =
    readCost m p.fieldBits q.1.length B.bits.length q.2.bits.length (unroll q.2.bits).steps := by
  have hv (f : Fin m → ℕ) :
      ((BitRun.vector p.fieldBits f).map List.length).sum = m*p.fieldBits := by
    simp [BitRun.vector,List.map_ofFn,Function.comp_def,CuttingStockProblem.Binary.word_length]
  have hl (f : Fin m → ℕ) : (BitRun.vector p.fieldBits f).length = m := List.length_ofFn
  have hn : (records p q).length = q.1.length := by simp [records]
  simp only [readSource,packet,BitRun.input,bind_steps,pure_steps,parseWord_spec,parseVec_spec,
    recordsRead,recordsSize,hn,ws,ds,stock,trim_steps,CuttingStockProblem.Binary.word_length,hv,hl,visits,
    readCost,vectorCost]
  omega

def total (m L : ℕ) :=
  readCost m L (side m) (m+L+1) (m+L+1) (6*side m+1) + bound m L + 1

theorem deliver_steps (hd : dim p q ≤ maxDim m) (he : q.2 ≤ 2^m) (hb : B ≤ goal p) :
    (deliver (packet p q B)).steps ≤ total m p.fieldBits := by
  have hf : Fits p q := ⟨hd,he⟩
  have hn := hf.plan p
  have hh := (unroll_bits q.2).2.trans (Nat.add_le_add_right (Nat.mul_le_mul_left 6 (hf.slots p)) 1)
  have hu := Nat.size_le.mpr (hf.small p)
  have hv := Nat.size_le.mpr (hb.trans_lt (power p).2.2)
  rw [← Nat.size_eq_bits_len] at hu hv
  have hread : (readSource (packet p q B)).steps ≤
      readCost m p.fieldBits (side m) (digits p) (digits p) (6*side m+1) := by
    rw [read_steps]
    have h₁ := Nat.mul_le_mul_right (recordLength m p.fieldBits) hn
    have h₂ := Nat.mul_le_mul_right (2*vectorCost m p.fieldBits+1) hn
    unfold readCost
    omega
  rw [deliver,bind_steps,read_eq]
  exact Nat.add_le_add_right (Nat.add_le_add hread (send_bound p hd he hb)) _

end CuttingStockProblem.Cells820.Packing
