/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_SerialSearch

/-! A program for one coordinate of (9.9). Its only runtime input is
the flat tape from MarkerStart. All offsets are fixed by the dimensions.
A fork copies the tape on the bit machine before running its two branches. -/
namespace FlatnessBits.PathCoordinate
open Binary Polynomial
open BitRoutine (chain)
open OperandBundle (fork paired)
open SharedMarkers (output)
variable {m n : ℕ}

def skip : ℕ → BitRoutine → BitRoutine
  | 0,q => q
  | j+1,q => FieldOps.drop.seq (skip j q)

theorem skipped (w : ℕ) (zs : List ℤ) {q : BitRoutine} {xs ys : Bits} (h : q.Emits xs ys) :
    (skip zs.length q).Emits (output w zs ++ xs) ys := by
  induction zs with
  | nil => exact h
  | cons z zs ih =>
    simp only [skip,output,List.flatMap_cons,List.append_assoc,Function.comp_apply]
    exact chain (FieldOps.dropped _ _) ih

def pick (i : Fin n) := skip i.val FieldOps.peek

theorem picked (w : ℕ) (v : Fin n → ℤ) (i : Fin n) (tail : Bits) :
    (pick i).Emits (output w (List.ofFn v) ++ tail) (word w (v i)) := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    simp only [List.ofFn_succ,output,List.flatMap_cons,Function.comp_apply,List.append_assoc]
    cases i using Fin.cases with
    | zero => exact FieldOps.peeked _ _
    | succ i => exact chain (FieldOps.dropped _ _) (ih (Fin.tail v) i)

def matrix (i : Fin m) (j : Fin n) := skip (i.val*n) (pick j)

theorem entry (w : ℕ) (D : Matrix (Fin m) (Fin n) ℤ) (i : Fin m) (j : Fin n)
    (tail : Bits) :
    (matrix i j).Emits (output w ((List.ofFn (fun a ↦ D a)).flatMap List.ofFn) ++ tail)
      (word w (D i j)) := by
  induction m with
  | zero => exact Fin.elim0 i
  | succ m ih =>
    rw [List.ofFn_succ,List.flatMap_cons,output,List.flatMap_append,List.append_assoc]
    cases i using Fin.cases with
    | zero =>
      simp only [matrix,Fin.val_zero,Nat.zero_mul,skip]
      exact picked _ _ _ _
    | succ i =>
      have hs := ih (Matrix.of fun a b ↦ D a.succ b) i
      have take := skipped w (List.ofFn (D 0)) hs
      rw [List.length_ofFn] at take
      have combine : ∀ a b q, skip (a+b) q = skip a (skip b q) := by
        intro a b q
        induction a with
        | zero => rw [zero_add,skip]
        | succ a ha => rw [Nat.succ_add,skip,ha,skip]
      rw [matrix,Fin.val_succ,Nat.succ_mul,Nat.add_comm,combine]
      exact take

def product : BitRoutine :=
  ⟨SerialProduct.code,fun l ↦ l*(10*l+7)+12*l+7,
    X*(10*X+7)+12*X+7,fun l ↦ by simp⟩

theorem product_word (w : ℕ) (x y : ℤ) :
    product.Emits (frame (word w x) ++ word w y) (word w (x*y)) :=
  BitRoutine.from_solver (p:=SerialProduct.solver) rfl
    (by intro l;simp [SerialProduct.solver,product]) (SerialProduct.produces w x y)

def row (d y : Fin n → BitRoutine) (o : BitRoutine) : List (Fin n) → BitRoutine
  | [] => o
  | j::js =>
    (fork ((fork (d j) (y j)).seq product) (row d y o js)).seq FieldOps.sum

theorem evaluated (w : ℕ) (d y : Fin n → ℤ) (o : ℤ) (xs : Bits)
    {a b : Fin n → BitRoutine} {c : BitRoutine}
    (hd : ∀ j, (a j).Emits xs (word w (d j)))
    (hy : ∀ j, (b j).Emits xs (word w (y j)))
    (ho : c.Emits xs (word w o)) (js : List (Fin n)) :
    (row a b c js).Emits xs (word w (o+(js.map fun j ↦ d j*y j).sum)) := by
  induction js with
  | nil => simpa [row] using ho
  | cons j js ih =>
    rw [row,List.map_cons,List.sum_cons,
      show o+(d j*y j+(js.map fun i ↦ d i*y i).sum) =
        d j*y j+(o+(js.map fun i ↦ d i*y i).sum) by ring]
    exact chain (paired (chain (paired (hd j) (hy j)) (product_word w _ _)) ih)
      (FieldOps.summed w _ _)

end FlatnessBits.PathCoordinate

namespace FlatnessBits.PathCoordinate
open Binary LiftPath QueuePathWriter
open SharedMarkers (output)
open MarkerStart (entries)
variable {k n : ℕ}

/-- The two dimensions alone determine the program. All matrix coefficients,
translations and terminal coordinates come from the input. -/
def coord (k : ℕ) : (n : ℕ) → Fin n → BitRoutine
  | 0 => Fin.elim0
  | n+1 => fun i ↦ if k = n+1 then pick i else
     row (matrix i) (fun j ↦ skip ((n+1)*n+(n+1)) (coord k n j))
       (skip ((n+1)*n) (pick i)) (List.finRange n)

theorem execution (p : LiftPath.Path k n) (z : Fin k → ℤ) (w : ℕ) (i : Fin n) :
    (coord k n i).Emits (output w (entries p z)) (word w (p.apply z i)) := by
  induction p with
  | stop =>
    have e : coord k k = pick := by
      cases k with
      | zero => funext j;exact Fin.elim0 j
      | succ q => rw [coord];simp
    rw [e]
    simpa [entries,fields,LiftPath.Path.apply] using picked w z i []
  | @step j D o p ih =>
    have hk : k ≠ j+1 := Nat.ne_of_lt (Nat.lt_succ_of_le p.dimension)
    let ds := (List.ofFn (fun i ↦ D i)).flatMap List.ofFn
    let os := List.ofFn o
    let rest := output w (entries p z)
    let tape := output w (entries (.step D o p) z)
    have eq : tape = output w ds ++ (output w os ++ rest) := by
      simp only [tape,rest,ds,os,entries,fields,output,List.flatMap_append,List.append_assoc]
    have hd (a : Fin j) : (matrix i a).Emits tape (word w (D i a)) := by
      rw [eq]; exact entry w D i a _
    have len : ds.length = (j+1)*j := MarkerStart.rows D
    have ho : (skip ((j+1)*j) (pick i)).Emits tape (word w (o i)) := by
      rw [eq,← len];exact skipped w ds (picked w o i rest)
    have hy (a : Fin j) : (skip ((j+1)*j+(j+1)) (coord k j a)).Emits tape (word w (p.apply z a)) := by
      have h := skipped w (ds++os) (ih a)
      rw [List.length_append,len,show os.length = j+1 from List.length_ofFn] at h
      rw [eq];simpa only [output,List.flatMap_append,List.append_assoc,rest] using h
    simp only [coord,if_neg hk]
    have hv := evaluated w (D i) (p.apply z) (o i) tape hd hy ho (List.finRange j)
    simpa only [← List.ofFn_eq_map,List.sum_ofFn,LiftPath.Path.apply,restore,Pi.add_apply,
      Matrix.mulVec,dotProduct,tape] using hv

end FlatnessBits.PathCoordinate
