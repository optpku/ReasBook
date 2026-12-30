/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap08.section_8_4.ch8_sec8_4_theorem_8_20.Assembly.Run

namespace CuttingStockProblem.Cells820.SearchDecode
open BitRun
open Writeback (packet block rowBlock ordinary extraRows patterns rowCost)

/-- Boolean success tag, data read, and original unconsumed suffix. -/
abbrev Part (α : Type) := Bool × α × Word

def magnitude : Word → Work (Part Word)
  | false::xs => pure (true,[],xs)
  | true::b::xs => do
    let (ok,bs,rest) ← magnitude xs
    return (ok,b::bs,rest)
  | _ => pure (false,[],[])

/-- Solver columns are nonnegative. Require a zero sign bit. -/
def field : Word → Work (Part Word)
  | false::xs => magnitude xs
  | _ => pure (false,[],[])

def coordinates : Vec → Word → Work (Part Vec)
  | [], xs => pure (true,[],xs)
  | _::ws, xs => do
    let (ok,x,rest) ← field xs
    let (ok',v,tail) ← coordinates ws rest
    return (ok && ok',x::v,tail)

def extras (widths : Vec) : Packing.Key → Word → Work (Part BitRun.Rows)
  | [], xs => pure (true,[],xs)
  | _::ks, xs => do
    let (ok,v,rest) ← coordinates widths xs
    let (ok',t,tail) ← extras widths ks rest
    return (ok && ok',([true],v)::t,tail)

/-- Read one count per stored pattern. The remaining columns are the
coordinates of the single rolls. Both loops retain failure and suffix. -/
def read (widths : Vec) (ks : Packing.Key) : List Vec → Word → Work (Part BitRun.Rows)
  | [], xs => extras widths ks xs
  | v::vs, xs => do
    let (ok,c,rest) ← field xs
    let (ok',t,tail) ← read widths ks vs rest
    return (ok && ok',(c,v)::t,tail)

lemma field_spec (n : ℕ) (tail : Word) :
    field (packet n ++ tail) = ⟨(true,n.bits,tail),1+2*n.bits.length⟩ := by
  simp only [packet,FlatnessBits.integer,Int.natAbs_natCast,Int.natCast_nonneg,
    not_lt.mpr,decide_false,List.cons_append,field,FlatnessBits.natural]
  induction n.bits with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.flatMap_cons,List.cons_append,List.nil_append,magnitude,ih,List.length_cons]
    congr 1

lemma coordinates_spec (widths : Vec) (v : List ℕ) (tail : Word)
    (h : widths.length = v.length) (w : ℕ) (hb : ∀ x ∈ v, x < 2^w) :
    let r := coordinates widths (block v ++ tail)
    r.out = (true,rowBlock v,tail) ∧ r.steps ≤ 1 + v.length * Writeback.readCost w := by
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
        List.append_assoc ..,coordinates,field_spec]
      simp only [bind_out,pure_out,ht.1,bind_steps,pure_steps,List.length_cons,Nat.succ_mul]
      exact ⟨rfl,by unfold Writeback.readCost at *; omega⟩

lemma extras_spec (widths : Vec) (zs : List (List ℕ)) (tail : Word) (w : ℕ)
    (h : ∀ z ∈ zs, widths.length = z.length ∧ ∀ x ∈ z, x < 2^w) :
    let r := extras widths (Packing.key zs.length) (block zs.flatten ++ tail)
    r.out = (true,extraRows zs,tail) ∧ r.steps ≤ 1 + zs.length * rowCost widths.length w := by
  induction zs with
  | nil => exact ⟨rfl,by simp [extras,Packing.key]⟩
  | cons z zs ih =>
    obtain ⟨hl,hb⟩ := h z (by simp)
    have hv := coordinates_spec widths z (block zs.flatten ++ tail) hl w hb
    have hr := ih fun y hy => h y (by simp [hy])
    dsimp only at hv hr
    rw [List.length_cons,show Packing.key (zs.length+1) = ()::Packing.key zs.length from
        List.replicate_succ,List.flatten_cons,
      show block (z ++ zs.flatten) = block z ++ block zs.flatten from List.flatMap_append,
      List.append_assoc,extras]
    simp only [bind_out,pure_out,hv.1,hr.1,bind_steps,pure_steps,Nat.succ_mul]
    rw [← hl] at hv
    refine ⟨rfl,?_⟩
    have e : rowCost widths.length w = widths.length * Writeback.readCost w + (4+2*w) :=
      by rw [rowCost,Nat.succ_mul]; rfl
    omega

lemma read_spec (widths : Vec) (vs : List (ℕ × List ℕ)) (zs : List (List ℕ)) (tail : Word)
    (w : ℕ) (hv : ∀ v ∈ vs, v.1 < 2^w)
    (hz : ∀ z ∈ zs, widths.length = z.length ∧ ∀ x ∈ z, x < 2^w) :
    let r := read widths (Packing.key zs.length) (patterns vs)
      (block (vs.map Prod.fst ++ zs.flatten) ++ tail)
    r.out = (true,ordinary vs ++ extraRows zs,tail) ∧
      r.steps ≤ 1 + (vs.length + zs.length) * rowCost widths.length w := by
  induction vs with
  | nil => simpa [patterns,read,ordinary] using extras_spec widths zs tail w hz
  | cons v vs ih =>
    have hc := Nat.size_le.mpr (hv v (by simp))
    rw [← Nat.size_eq_bits_len] at hc
    have hr := ih fun y hy => hv y (by simp [hy])
    dsimp only at hr
    rw [show patterns (v::vs) = rowBlock v.2 :: patterns vs from rfl,read,
      show block ((v::vs).map Prod.fst ++ zs.flatten) =
        packet v.1 ++ block (vs.map Prod.fst ++ zs.flatten) from rfl,
      List.append_assoc,field_spec]
    simp only [bind_out,pure_out,hr.1,bind_steps,pure_steps,List.length_cons,
      Nat.succ_add,Nat.succ_mul]
    have e : 4+2*w ≤ rowCost widths.length w :=
      Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
    exact ⟨rfl,by omega⟩

end CuttingStockProblem.Cells820.SearchDecode
