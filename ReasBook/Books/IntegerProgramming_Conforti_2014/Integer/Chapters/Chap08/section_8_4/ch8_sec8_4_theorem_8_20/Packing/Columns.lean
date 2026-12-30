/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap08.section_8_4.ch8_sec8_4_theorem_8_20.Packing.Loops

namespace CuttingStockProblem.Cells820.Packing
open BitRun FlatnessBits

/-- Input layout for the construction stage. Natural fields are
little-endian, and the separate rolls are represented by list slots. -/
structure Source where
  widths : Vec
  stock : Word
  demand : Vec
  patterns : List Vec
  slots : Key
  budget : Word

abbrev Column := Vec ⊕ (Key × Key × Word)

def indexed (xs : Vec) : Work (List (Key × Word)) := do
  let ks ← ids xs
  visit (fun k => do return (k, ← fetch k xs)) ks

def columnsOf (a : Source) : Work (List Column) := do
  let head ← visit (fun v => pure (Sum.inl v : Column)) a.patterns
  let ks ← ids a.slots
  let w ← indexed a.widths
  let tail ← expand (fun j => visit (fun i => pure (Sum.inr (j,i) : Column)) w) ks
  copyOnto tail head

lemma ids_spec {α : Type} {n : ℕ} {xs : List α} (h : xs.length = n) :
    (ids xs).out = List.ofFn fun i : Fin n => key i.val := by subst n; exact ids_eq _

lemma indexed_ok {n : ℕ} (f : Fin n → Word) :
    (indexed (List.ofFn f)).out = List.ofFn fun i => (key i.val,f i) := by
  simp only [indexed,bind_out,ids_spec (List.length_ofFn (f:=f)),visit_spec,List.map_ofFn,
    Function.comp_def,fetch_eq,pure_out]

variable {m : ℕ} (p : CuttingStockProblem m) (q : Job p) (B : ℕ)

def vec {n : ℕ} (v : Fin n → ℕ) : Vec := List.ofFn fun i => (v i).bits
def source : Source :=
  ⟨vec p.width,p.stockWidth.bits,vec p.demand,q.1.map (fun s => vec s.val),key q.2,B.bits⟩

def column : Col p q → Column
  | .inl j => .inl (vec (q.1.get j).val)
  | .inr (r,k) => .inr (key r.val,key k.val,(p.width k).bits)

def order := List.ofFn fun i => column p q ((number p q).symm i)

lemma pairs {α : Type} {s t : ℕ} (f : Fin s × Fin t → α) :
    (List.ofFn fun i => f (finProdFinEquiv.symm i)) =
    (List.ofFn fun i : Fin s => List.ofFn fun j : Fin t => f (i,j)).flatten := by
  rw [List.ofFn_mul]
  congr 1
  apply congrArg List.ofFn
  funext i
  apply congrArg List.ofFn
  funext j
  congr 1
  apply finProdFinEquiv.symm_apply_eq.mpr
  ext
  simp [finProdFinEquiv,Nat.mul_comm,Nat.add_comm]

lemma order_eq : order p q = q.1.map (fun s => Sum.inl (vec s.val) : p.Roll → Column) ++
    (List.ofFn fun r : Fin q.2 => List.ofFn fun k : Fin m =>
      (Sum.inr (key r.val,key k.val,(p.width k).bits) : Column)).flatten := by
  unfold order dim
  rw [List.ofFn_add]
  have l (i : Fin q.1.length) :
      (number p q).symm (Fin.castAdd (q.2*m) i) = .inl i :=
    (number p q).symm_apply_eq.mpr rfl
  have r (i : Fin (q.2*m)) :
      (number p q).symm (Fin.natAdd q.1.length i) = .inr (finProdFinEquiv.symm i) := by
    apply (number p q).symm_apply_eq.mpr
    change _ = Fin.natAdd _ (finProdFinEquiv (finProdFinEquiv.symm i))
    rw [Equiv.apply_symm_apply]
  simp only [r]
  rw [pairs (fun v => column p q (.inr v))]
  congr 1
  conv => rhs; arg 2; rw [← List.ofFn_get q.1]
  rw [List.map_ofFn]
  apply congrArg List.ofFn
  funext i
  exact congrArg (column p q) (l i)

lemma columns_ok : (columnsOf (source p q B)).out = order p q := by
  rw [order_eq]
  simp only [columnsOf,source,vec,bind_out,visit_spec,pure_out,List.map_map,Function.comp_def,
    ids_spec (key_length _),indexed_ok,expand_spec,copy_spec,List.flatMap_def,List.map_ofFn]

@[simp] lemma order_length : (order p q).length = dim p q := List.length_ofFn

end CuttingStockProblem.Cells820.Packing
