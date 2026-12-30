/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_Cursor
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_FieldSystem

/-! Rows consume unary markers. Each recursive return takes exactly one right-hand
side entry, starting with the first. The column bound controls only the header. -/
namespace FlatnessBits.MarkerRows
open FieldReader FieldSystem ReadSystem
open Conforti96.RationalOrthogonal
variable {m n : ℕ}

structure Body (n : ℕ) where
  m : ℕ
  entries : Fin m → Fin n → WordReduce.Fields
  rhs : Fin m → WordReduce.Fields

def markers (m : ℕ) := List.replicate m true ++ [false]

theorem shorter {xs rest : Bits} {t : ℕ}
    (h : ReadDigits.trace signCode 3 ⟨0,xs,[],[]⟩ = some ([true],rest,t)) :
    rest.length < xs.length := by
  cases xs with
  | nil => contradiction
  | cons b xs =>
    rw [signed_spec] at h
    cases h
    simp

def walk (n : ℕ) (ms xs : Bits) : Option (Body n × Bits × ℕ) :=
  match _h : ReadDigits.trace signCode 3 ⟨0,ms,[],[]⟩ with
  | some ([false],[],t) => some (⟨0,Fin.elim0,Fin.elim0⟩,xs,t)
  | some ([true],rest,t) => do
    let (row,ys,u) ← many Cursor.read n xs
    let (r,zs,v) ← walk n rest ys
    let (q,tail,w) ← Cursor.read zs
    return (⟨r.m+1,Fin.cons row r.entries,Fin.snoc r.rhs q⟩,tail,t+u+v+w)
  | _ => none
termination_by ms.length
decreasing_by exact shorter _h

def matrix (A : Fin m → Vec n) := (List.ofFn A).flatMap rationals

def fields (A : Fin m → Vec n) (b : Fin m → ℚ) : Body n :=
  ⟨m,fun i j ↦ data (A i j),fun i ↦ data (b i)⟩

def ticks (A : Fin m → Vec n) (b : Fin m → ℚ) := 3*(m+1)+grid A+rowCost b

theorem split_rhs (b : Fin (m+1) → ℚ) :
    rationals b = rationals (Fin.init b) ++ rational (b (Fin.last m)) := by
  rw [rationals,List.ofFn_succ',List.concat_eq_append,List.flatMap_append,List.flatMap_singleton]
  rfl

theorem row_charge (b : Fin (m+1) → ℚ) :
    rowCost b = rowCost (Fin.init b) + cost (b (Fin.last m)).num (b (Fin.last m)).den :=
  Fin.sum_univ_castSucc _

theorem walk_spec (A : Fin m → Vec n) (b : Fin m → ℚ) (tail : Bits) :
    walk n (markers m) (matrix A ++ (rationals b ++ tail)) =
      some (fields A b,tail,ticks A b) := by
  induction m generalizing tail with
  | zero =>
    have e : (Fin.elim0 : Fin 0 → Fin n → WordReduce.Fields) =
        fun i j ↦ data (A i j) := Subsingleton.elim _ _
    have f : (Fin.elim0 : Fin 0 → WordReduce.Fields) =
        fun i ↦ data (b i) := Subsingleton.elim _ _
    rw [show markers 0 = [false] from rfl,walk,signed_spec]
    simp [fields,e,f,matrix,rationals,ticks,grid,rowCost]
  | succ m ih =>
    let T : Fin m → Vec n := fun i ↦ A i.succ
    let v := Fin.init b
    let q := b (Fin.last m)
    have hm : markers (m+1) = true::markers m := by
      rw [markers,List.replicate_succ,List.cons_append]; rfl
    have ha : matrix A = rationals (A 0) ++ matrix T := by
      rw [matrix,List.ofFn_succ,List.flatMap_cons]; rfl
    have e : Fin.cons (fun j ↦ data (A 0 j)) (fun i j ↦ data (T i j)) =
        fun i j ↦ data (A i j) := Fin.cons_self_tail (fun i j ↦ data (A i j))
    have f : Fin.snoc (α := fun _ : Fin (m+1) ↦ WordReduce.Fields)
        (fun i ↦ data (v i)) (data q) = fun i ↦ data (b i) :=
      Fin.snoc_init_self (fun i ↦ data (b i))
    have hc : ticks A b = 3+rowCost (A 0)+ticks T v+cost q.num q.den := by
      have hg : grid A = rowCost (A 0) + grid T := Fin.sum_univ_succ _
      rw [ticks,hg,row_charge,ticks]
      unfold v q
      omega
    rw [hm,ha,split_rhs,List.append_assoc,List.append_assoc,walk,signed_spec]
    simp only [Cursor.read_eq,row_spec,Option.bind_eq_bind,Option.bind_some]
    rw [ih T v (rational q ++ tail)]
    simp only [Option.bind_some,execution,Option.pure_def,fields,e,f,hc]

end FlatnessBits.MarkerRows
