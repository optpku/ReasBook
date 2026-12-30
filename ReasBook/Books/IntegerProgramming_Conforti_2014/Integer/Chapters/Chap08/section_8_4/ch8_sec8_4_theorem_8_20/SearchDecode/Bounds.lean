/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap08.section_8_4.ch8_sec8_4_theorem_8_20.SearchDecode.Check

namespace CuttingStockProblem.Cells820.SearchDecode
open BitRun
def widthCost (n L : ℕ) := dotBound L n + 2*(3*L+n)+7

lemma legal_cost {L n : ℕ} {r : BitRun.Rows} {v : Vec} {s : Word}
    (hr : Shape L n r) (hv : Fits L v) (hs : s.length ≤ L) :
    (legal v s r).steps ≤ 1+r.length * widthCost v.length L := by
  induction r with
  | nil => simp [legal]
  | cons e t ih =>
    obtain ⟨c,w⟩ := e
    have ht := ih fun x hx => hr x (List.mem_cons_of_mem _ hx)
    obtain ⟨hl,hb⟩ := dot_le hv (hr (c,w) (List.mem_cons_self ..)).2.1
    dsimp only at hb hl
    simp only [legal,bind_steps,pure_steps,le_steps,List.length_cons,Nat.succ_mul]
    unfold widthCost at *
    omega

def checkCost (m L K : ℕ) :=
  (1+K*widthCost m L) + (1+m*demandCost L K) +
    (1+K*(2*(L+K)+2)) + (2*(L+K)+3) + 5

def capacity (m : ℕ) := maxDim m + 2^m
def unitCost (m L : ℕ) :=
  1 + capacity m * Writeback.rowCost m L + checkCost m L (capacity m) + 3

lemma short {n L : ℕ} (h : n < 2^L) : n.bits.length ≤ L := by
  rw [Nat.size_eq_bits_len]
  exact Nat.size_le.mpr h

lemma fit {n L : ℕ} {v : Fin n → ℕ} (h : ∀ i, v i < 2^L) :
    Fits L (Packing.vec v) := by
  intro x hx
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx
  exact short (h i)

variable {m : ℕ} (p : CuttingStockProblem m)

lemma width_small (i : Fin m) : p.width i < 2^digits p :=
  (p.width_le_stockWidth i).trans_lt ((le_max_left _ _).trans_lt (power p).2.1)

lemma render_shape {t : p.Table} {B : ℕ} (hg : Good p B t) (hb : B ≤ goal p) :
    Shape (digits p) m (render p t) := by
  intro x hx
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp hx
  have hc := hg.2
  rw [p.table_objective,countRolls] at hc
  have hn : e.2 ≤ (t.map Prod.snd).sum :=
    List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.mem_map_of_mem he)
  exact ⟨short (hn.trans_lt ((hc.trans hb).trans_lt (power p).2.2)),
    fit (fun i => (p.roll_le e.1 i).trans_lt (power p).2.1), List.length_ofFn.le⟩

lemma check_cost (q : Job p) {B K : ℕ} (hb : B ≤ goal p) {r : BitRun.Rows}
    (hr : Shape (digits p) m r) (hk : r.length ≤ K) :
    (check (Packing.source p q B) r).steps ≤ checkCost m (digits p) K := by
  have hw := legal_cost hr (fit (width_small p))
    (short (show p.stockWidth < 2^digits p from (le_max_left _ _).trans_lt (power p).2.1))
  have hd := BitRun.demand_le hr (fit (fun i => (p.demand_le i).trans_lt (power p).2.1)) hk
  have ht := total_le hr
  have hB := short (hb.trans_lt (power p).2.2)
  rw [show (Packing.vec p.width).length = m from List.length_ofFn] at hw
  rw [show (Packing.vec p.demand).length = m from List.length_ofFn] at hd
  have hl := hw.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hk) _)
  have hu : (total r).steps ≤ 1 + K*(2*(digits p+K)+2) := ht.2.trans (by gcongr)
  simp only [check,Packing.source,bind_steps,pure_steps,le_steps,checkCost]
  omega

open Polynomial

noncomputable def costPoly (m : ℕ) : Polynomial ℕ :=
  let D := C m + X + C 1
  let K := C (capacity m)
  let dot := fun n => C 1+n*(C 1+D*(C 6*D+C 2)+C 2*(C 3*D+n)+C 3)
  let w := dot (C m) + C 2*(C 3*D+C m) + C 7
  let d := dot K + C 4*(C 3*D+K)+C 4*K+C 15
  let c := (C 1+K*w)+(C 1+C m*d)+(C 1+K*(C 2*(D+K)+C 2))+(C 2*(D+K)+C 3)+C 5
  C 1 + K*(C (m+1)*(C 4+C 2*D)) + c + C 3

theorem eval_cost : (costPoly m).eval p.fieldBits = unitCost m (digits p) := by
  simp only [costPoly,eval_add,eval_mul,eval_C,eval_X]
  rfl

end CuttingStockProblem.Cells820.SearchDecode
