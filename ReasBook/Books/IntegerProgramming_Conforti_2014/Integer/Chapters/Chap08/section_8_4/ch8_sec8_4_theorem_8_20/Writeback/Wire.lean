/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap08.section_8_4.ch8_sec8_4_theorem_8_20.Writeback.Extract

namespace CuttingStockProblem.Cells820.Writeback
open BitRun

variable {m : ℕ} (p : CuttingStockProblem m)

def frontRows (q : Job p) (b : Counts p q) : List (ℕ × List ℕ) :=
  List.ofFn fun j => (b j,List.ofFn (q.1.get j).val)

def tailRows (q : Job p) (z : Extras p q) : List (List ℕ) :=
  List.ofFn fun j => List.ofFn (z j)

def planBits (q : Job p) : List Vec := q.1.map fun r => rowBlock (List.ofFn r.val)
def slots (q : Job p) : Word := List.replicate q.2 false

/-- Column order of the concrete feasibility system, without any permutation
at run time. -/
def body (q : Job p) (b : Counts p q) (z : Extras p q) :=
  block (List.ofFn b ++ (tailRows p q z).flatten)

def receive (q : Job p) :=
  fromWire (stock p) (ws p) (slots p q) (planBits p q)

variable (q : Job p) (b : Counts p q) (z : Extras p q)
    (hz : ∀ j, ∑ i, p.width i * z j i ≤ p.stockWidth)

lemma front_eq : patterns (frontRows p q b) = planBits p q := by
  unfold patterns frontRows planBits
  rw [List.map_ofFn]
  exact List.ofFn_getElem_eq_map q.1 (fun r => rowBlock (List.ofFn r.val))

lemma binary_rows :
    ordinary (frontRows p q b) ++ extraRows (tailRows p q z) =
      reprRows p Nat.bits (recover p q b z hz) := by
  simp only [ordinary,extraRows,frontRows,tailRows,reprRows,recover,join,rowBlock,
    List.map_append,List.map_ofFn,Function.comp_def]
  rfl

lemma ws_length : (ws p).length = m := List.length_ofFn

lemma front_small (ho : (p.tableUsage (recover p q b z hz)).IsOptimal p.demand) :
    ∀ v ∈ frontRows p q b, v.1 < 2^p.fieldBits := by
  intro v hv
  obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hv
  apply lt_of_le_of_lt _ p.field_fits
  apply counts p ho (q.1.get j,b j)
  exact List.mem_append_left _ (List.mem_ofFn.mpr ⟨j,rfl⟩)

lemma tail_small (hz : ∀ j, ∑ i, p.width i * z j i ≤ p.stockWidth) :
    ∀ v ∈ tailRows p q z, (ws p).length = v.length ∧
      ∀ x ∈ v, x < 2^p.fieldBits := by
  intro v hv
  obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hv
  refine ⟨(ws_length p).trans List.length_ofFn.symm,?_⟩
  intro x hx
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx
  exact (p.roll_le ⟨z j,(mem_cutting_patterns_iff _ _ _).mpr (hz j)⟩ i).trans_lt p.field_fits

lemma extract_spec (ho : (p.tableUsage (recover p q b z hz)).IsOptimal p.demand) :
    let r := collectRows (ws p) (slots p q) (planBits p q) (body p q b z)
    r.out = reprRows p Nat.bits (recover p q b z hz) ∧
    r.steps ≤ 1 + (q.1.length+q.2) * rowCost m p.fieldBits := by
  have h := collect_spec (ws p) (frontRows p q b) (tailRows p q z) p.fieldBits
    (front_small p q b z hz ho) (tail_small p q z hz)
  rw [binary_rows p q b z hz,front_eq,ws_length,
    show (frontRows p q b).map Prod.fst = List.ofFn b by
      simp [frontRows,List.map_ofFn,Function.comp_def],
    show (frontRows p q b).length = q.1.length from List.length_ofFn,
    show (tailRows p q z).length = q.2 from List.length_ofFn] at h
  exact h

lemma receive_exact (ho : (p.tableUsage (recover p q b z hz)).IsOptimal p.demand) :
    let r := receive p q (false :: body p q b z)
    r.out = (p.encode (recover p q b z hz)).1 ∧
    r.steps ≤ 3 + 12*(p.encode (recover p q b z hz)).1.length := by
  obtain ⟨hr,hc⟩ := extract_spec p q b z hz ho
  simp only [receive,fromWire,bind_out,bind_steps,hr,writeRows_repr p Nat.bits value_bits]
  refine ⟨(emit_exact p _).1,?_⟩
  have hu : rowCost m p.fieldBits ≤ 6*((m+1)*p.fieldBits) := by
    have hw : 1 ≤ p.fieldBits := Nat.succ_pos _
    unfold rowCost readCost
    nlinarith [Nat.mul_le_mul_left m hw]
  have hl : (q.1.length+q.2) * rowCost m p.fieldBits ≤
      6*(p.encode (recover p q b z hz)).1.length := by
    rw [(p.encode_size _).1,recover_length]
    exact (Nat.mul_le_mul_left _ hu).trans_eq (by ring)
  have he := emit_linear p (recover p q b z hz)
  omega

/-- Final writer including consumption of the canonical ILP answer and
assembly of the table. Only a shape bound on the job is used. -/
theorem receive_spec (ho : (p.tableUsage (recover p q b z hz)).IsOptimal p.demand)
    (hq : q.1.length+q.2 ≤ bound m) :
    let r := receive p q (false :: body p q b z)
    Fast820.unpack p r.out = some (recover p q b z hz) ∧
      r.out.length ≤ Fast820.limit p 3 3 ∧ r.steps ≤ Fast820.limit p 39 3 := by
  obtain ⟨hr,hc⟩ := receive_exact p q b z hz ho
  dsimp only
  rw [hr]
  have ht := (recover_length p q b z hz).le.trans hq
  refine ⟨unpack_optimal p ho,output_length p ht,?_⟩
  have h : 1 ≤ p.fieldBits * 2^(3*m) := Nat.mul_pos (Nat.succ_pos _) (Nat.two_pow_pos _)
  refine hc.trans (le_trans ?_ (Nat.mul_le_mul_right (39*2^(3*m)) (width_le p)))
  nlinarith [volume p ht]

end CuttingStockProblem.Cells820.Writeback
