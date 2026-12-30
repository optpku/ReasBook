/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap08.section_8_4.ch8_sec8_4_theorem_8_20.SearchDecode.Bounds

namespace CuttingStockProblem.Cells820.SearchDecode
open BitRun
open Writeback (frontRows tailRows body recover_length)

variable {m : ℕ} (p : CuttingStockProblem m) (q : Job p)
    {B : ℕ} {b : Counts p q} {z : Extras p q}

/-- Intermediate witnesses can have zero patterns with counts larger
than largestEntry. Their counts are bounded instead by the current budget. -/
theorem read_body (r : Rows p q B b z) (hb : B ≤ goal p) (tail : Word) :
    let a := Packing.source p q B
    let y := read a.widths a.slots a.patterns (body p q b z ++ tail)
    y.out = (true,render p (recover p q b z r.1),tail) ∧
    y.steps ≤ 1+(q.1.length+q.2)*Writeback.rowCost m (digits p) := by
  have hv : ∀ v ∈ frontRows p q b, v.1 < 2^digits p := by
    intro v h
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp h
    have hc : b j ≤ ∑ i, b i :=
      Finset.single_le_sum (f:=b) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
    exact ((hc.trans (Nat.le_add_right _ _)).trans r.2.2).trans_lt (hb.trans_lt (power p).2.2)
  have hz : ∀ t ∈ tailRows p q z, (Packing.vec p.width).length = t.length ∧
      ∀ x ∈ t, x < 2^digits p := by
    intro t h
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp h
    refine ⟨List.length_ofFn.trans List.length_ofFn.symm,?_⟩
    intro x hx
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx
    exact (p.roll_le ⟨z j,(mem_cutting_patterns_iff _ _ _).mpr (r.1 j)⟩ i).trans_lt (power p).2.1
  have he : Writeback.planBits p q = (Packing.source p q B).patterns := by
    simp only [Writeback.planBits,Packing.source,Writeback.rowBlock,List.map_ofFn]
    rfl
  have h := read_spec (Packing.vec p.width) (frontRows p q b) (tailRows p q z) tail
    (digits p) hv hz
  rw [Writeback.binary_rows p q b z r.1,Writeback.front_eq,he,
    show (Packing.vec p.width).length = m from List.length_ofFn,
    show (frontRows p q b).map Prod.fst = List.ofFn b by
      simp [frontRows,List.map_ofFn,Function.comp_def],
    show (frontRows p q b).length = q.1.length from List.length_ofFn,
    show (tailRows p q z).length = q.2 from List.length_ofFn] at h
  exact h

theorem trailing (r : Rows p q B b z) (hb : B ≤ goal p) (x : Bool) (xs : Word) :
    (decode (Packing.source p q B) (false :: (body p q b z ++ x::xs))).out = none := by
  simp only [decode,bind_out,(read_body p q r hb (x::xs)).1]
  rfl

lemma capacity_le (hf : Transfer.Fits p q) : q.1.length+q.2 ≤ capacity m :=
  Nat.add_le_add ((Nat.le_add_right _ _).trans hf.1) hf.2

theorem decode_body (r : Rows p q B b z) (hb : B ≤ goal p) (hf : Transfer.Fits p q) :
    let y := decode (Packing.source p q B) (false :: body p q b z)
    y.out = some (some (render p (recover p q b z r.1))) ∧
    y.steps ≤ unitCost m (digits p) := by
  have h := read_body p q r hb []
  rw [List.append_nil] at h
  have hg : Good p B (recover p q b z r.1) := recover_spec p q B b z r
  have hk : (render p (recover p q b z r.1)).length ≤ capacity m := by
    rw [render,Writeback.reprRows,List.length_map,recover_length]
    exact capacity_le p q hf
  have hc := check_cost p q hb (render_shape p hg hb) hk
  have hu := h.2.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (capacity_le p q hf)) _)
  have hv := (check_iff p q _ _).mpr hg
  simp only [decode,bind_out,bind_steps,h.1,List.isEmpty_nil,Bool.and_self,
    if_true,hv,pure_out,pure_steps]
  exact ⟨trivial,by unfold unitCost; omega⟩

end CuttingStockProblem.Cells820.SearchDecode
