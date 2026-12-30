/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap08.section_8_4.ch8_sec8_4_theorem_8_20.SearchDecode.Read

namespace CuttingStockProblem.Cells820.SearchDecode
open BitRun Binary
open Writeback (value_bits reprRows)

def legal (widths : Vec) (stock : Word) : BitRun.Rows → Work Bool
  | [] => pure true
  | (_,v)::ts => do
    let x ← dotBits widths v
    let h ← leBits x stock true
    let t ← legal widths stock ts
    return h && t

def check (a : Packing.Source) (r : BitRun.Rows) : Work Bool := do
  let w ← legal a.widths a.stock r
  let d ← demandOK r a.demand
  let n ← total r
  let b ← leBits n a.budget true
  return w && d && b

/-- Outer none is a rejected packet. Only the singleton [true] reports
infeasibility. No checking loop requires arithmetic on unbounded registers. -/
def decode (a : Packing.Source) : Word → Work (Option (Option BitRun.Rows))
  | [true] => pure (some none)
  | false::xs => do
    let (ok,rs,tail) ← read a.widths a.slots a.patterns xs
    if ok && tail.isEmpty then
      let yes ← check a rs
      return if yes then some (some rs) else none
    else pure none
  | _ => pure none

theorem negative_iff (a : Packing.Source) (xs : Word) :
    (decode a xs).out = some none ↔ xs = [true] := by
  cases xs with
  | nil => simp [decode]
  | cons b xs =>
    cases b
    · simp only [decode,bind_out]
      split <;> simp
    · cases xs <;> simp [decode]

lemma dot (n : ℕ) (f g : Fin n → ℕ) :
    value (dotBits (Packing.vec f) (Packing.vec g)).out = ∑ i, f i * g i := by
  induction n with
  | zero => simp [Packing.vec,dotBits,value]
  | succ n ih =>
    unfold Packing.vec
    rw [List.ofFn_succ,List.ofFn_succ (f:=fun i => (g i).bits),Fin.sum_univ_succ]
    simp [dotBits,value_bits]
    exact ih _ _

variable {α : Type}

def matrix {n : ℕ} (c : α → ℕ) (v : α → Fin n → ℕ) (t : List α) :=
  t.map fun e => ((c e).bits,Packing.vec (v e))

lemma production {n : ℕ} (c : α → ℕ) (v : α → Fin (n+1) → ℕ) (t : List α) :
    value (amount (matrix c v t)).out = (t.map (fun e => v e 0 * c e)).sum := by
  induction t with
  | nil => rfl
  | cons a t ih =>
    change value (amount (((c a).bits,Packing.vec (v a))::matrix c v t)).out = _
    have he : Packing.vec (v a) =
        (v a 0).bits :: Packing.vec (fun i => v a i.succ) := List.ofFn_succ
    rw [he]
    simp [amount,ih,value_bits]

lemma demand {n : ℕ} (c : α → ℕ) (v : α → Fin n → ℕ) (t : List α)
    (d : Fin n → ℕ) :
    (demandOK (matrix c v t) (Packing.vec d)).out = true ↔
    ∀ i, (t.map (fun e => v e i * c e)).sum = d i := by
  induction n with
  | zero => simp [Packing.vec,demandOK]
  | succ n ih =>
    have he : Packing.vec d = (d 0).bits :: Packing.vec (fun i => d i.succ) := List.ofFn_succ
    have ht : (visit (fun e : Row => pure (e.1,e.2.tail)) (matrix c v t)).out =
        matrix c (fun e i => v e i.succ) t := by
      simp [matrix,Packing.vec,Function.comp_def,List.ofFn_succ]
    rw [he,demandOK,bind_out,bind_out,bind_out,bind_out,pure_out,Bool.and_eq_true,eq_spec,
      production,value_bits,ht,ih,Fin.forall_fin_succ]

variable {m : ℕ} (p : CuttingStockProblem m)
def render := reprRows p Nat.bits

lemma legal_true (t : p.Table) :
    (legal (Packing.vec p.width) p.stockWidth.bits (render p t)).out = true := by
  induction t with
  | nil => rfl
  | cons e t ih =>
    change (legal _ _ ((e.2.bits,Packing.vec e.1.val) :: render p t)).out = true
    rw [legal,bind_out,bind_out,bind_out,pure_out,Bool.and_eq_true,le_true,dot,value_bits]
    exact ⟨(mem_cutting_patterns_iff _ _ _).mp e.1.property,ih⟩

lemma total_eq (t : p.Table) : value (total (render p t)).out = p.countRolls t := by
  induction t with
  | nil => rfl
  | cons e t ih =>
    change value (total ((e.2.bits,Packing.vec e.1.val) :: render p t)).out = _
    rw [total,bind_out,plus_value,value_bits,ih]
    simp [countRolls]

theorem check_iff (q : Job p) (B : ℕ) (t : p.Table) :
    (check (Packing.source p q B) (render p t)).out = true ↔ Good p B t := by
  have h : (demandOK (render p t) (Packing.vec p.demand)).out = true ↔
      ExactDemand p.demand (p.tableUsage t) := by
    rw [p.table_exact]
    exact demand Prod.snd (fun e : p.Roll × ℕ => e.1.val) t p.demand
  simp only [check,Packing.source,bind_out,pure_out,Bool.and_eq_true,legal_true,
    true_and,h,le_true,total_eq,value_bits,Good,p.table_objective]

end CuttingStockProblem.Cells820.SearchDecode
