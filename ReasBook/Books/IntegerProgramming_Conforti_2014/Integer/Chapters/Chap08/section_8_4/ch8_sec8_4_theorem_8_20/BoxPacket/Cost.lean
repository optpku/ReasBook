/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap08.section_8_4.ch8_sec8_4_theorem_8_20.BoxPacket.Construction

namespace CuttingStockProblem.Cells820.BoxPacket
open BitRun FlatnessBits Packing Windows

/-- Explicit component bound, with two resumptions separating the
three stages. The relay is charged by its instruction count. -/
def budget (m L : ℕ) :=
  materialCost m L + shapeCost (m+1) + serializeCost (Windows.height m) (wireBound m L) + 1 +
    (2*wireBound m L + 2) + 1

def single (m L : ℕ) := 4096*(m+1)^3*(L+1)

lemma budget_le (m L : ℕ) : budget m L ≤ single m L := by
  have ha : (Windows.height m).size ≤ Windows.height m := Nat.size_le.mpr Nat.lt_two_pow_self
  have hb : (m+1).size ≤ m+1 := Nat.size_le.mpr Nat.lt_two_pow_self
  unfold budget single materialCost vectorCost shapeCost blockCost facetCost lineCost
    serializeCost wireBound Windows.height
  unfold Windows.height at ha
  ring_nf at ha hb ⊢
  omega

variable {m : ℕ} (p : CuttingStockProblem m) (a : Window p)

lemma serialize_le :
    (serialize (columns p) (List.ofFn (rowData p a))).steps ≤
      serializeCost (Windows.height m) (wireBound m p.fieldBits) := by
  have hs : m+1 ≤ Windows.height m := Nat.le_add_right ..
  have hc : (columns p).length ≤ Windows.height m := List.length_ofFn.le.trans hs
  have hr : (List.ofFn (rowData p a)).length ≤ Windows.height m := by
    rw [List.length_ofFn,size,Windows.rows_length,Windows.height]
  have hw (r : Line) (h : r ∈ List.ofFn (rowData p a)) : r.1.length ≤ Windows.height m := by
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp h
    rw [rowData,List.length_ofFn]
    exact hs
  refine (serialize_steps hc hr hw).trans ?_
  have h := encode_eq p a
  rw [encode,bind_out,assemble_eq] at h
  rw [h]
  have := Windows.payload_length p a
  unfold serializeCost
  gcongr

theorem transmit_le :
    (transmit (BitRun.input p) (endpoints p a)).steps ≤ budget m p.fieldBits := by
  rw [transmit_steps,encode,bind_steps,assemble_eq]
  unfold budget
  exact Nat.add_le_add_right (Nat.add_le_add
    (Nat.add_le_add_right (Nat.add_le_add (assemble_steps p a) (serialize_le p a)) _)
    (Nat.add_le_add_right (Nat.mul_le_mul_left _ (Windows.payload_length p a)) _)) _

def charge := (transmit (BitRun.input p) (endpoints p a)).steps

theorem charge_le : charge p a ≤ single m p.fieldBits :=
  (transmit_le p a).trans (budget_le ..)

theorem one_visit :
    let run := transmit (BitRun.input p) (endpoints p a)
    run.out = Windows.payload p a ∧ run.steps ≤ single m p.fieldBits ∧
      run.out.length ≤ wireBound m p.fieldBits := by
  exact ⟨transmit_eq p a, charge_le p a,
    by rw [transmit_eq]; exact Windows.payload_length p a⟩

lemma single_uniform : single m p.fieldBits ≤ Fast820.limit p 8192 3 := by
  have ha : p.fieldBits ≤ cutting_stock_log_factor p.largestEntry := by
    unfold fieldBits cutting_stock_log_factor
    rw [Nat.log2_eq_log_two,Nat.log2_eq_log_two]
    exact Nat.succ_le_succ (Nat.log_mono_right (Nat.le_succ _))
  have hb : 1 ≤ cutting_stock_log_factor p.largestEntry := Nat.succ_pos _
  have hm : m+1 ≤ 2^m := Nat.lt_two_pow_self
  calc
    _ ≤ 4096*(2^m)^3*(2*cutting_stock_log_factor p.largestEntry) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hm _)) (by omega)
    _ = Fast820.limit p 8192 3 := by
      unfold Fast820.limit
      rw [Nat.mul_comm 3 m,pow_mul]
      ring

theorem charge_uniform : charge p a ≤ Fast820.limit p 8192 3 :=
  (charge_le p a).trans (single_uniform p)

end CuttingStockProblem.Cells820.BoxPacket
