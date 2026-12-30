/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_FieldReader

/-! Read a rectangular system and its right hand side from one canonical tape. -/
namespace FlatnessBits.FieldSystem
open SystemReader FieldReader
open ReadSystem (many)
open Conforti96.RationalOrthogonal
variable {m n : ℕ}

def grid (A : Fin m → Vec n) := ∑ i, rowCost (A i)

theorem rows (A : Fin m → Vec n) (tail : Bits) :
    many (many read n) m ((List.ofFn A).flatMap rationals ++ tail) =
      some ((fun i j ↦ data (A i j)),tail,grid A) := by
  induction m with
  | zero =>
    have e : (Fin.elim0 : Fin 0 → Fin n → WordReduce.Fields) =
        fun i j ↦ data (A i j) := Subsingleton.elim _ _
    simp [many,grid,e]
  | succ m ih =>
    let V := fun i : Fin m ↦ A i.succ
    have e : Fin.cons (fun j ↦ data (A 0 j)) (fun i j ↦ data (V i j)) =
        fun i j ↦ data (A i j) := Fin.cons_self_tail (fun i j ↦ data (A i j))
    rw [List.ofFn_succ,List.flatMap_cons,List.append_assoc,many]
    simp only [row_spec,Option.bind_eq_bind,Option.bind_some]
    rw [ih V,Option.bind_some]
    simp only [Option.pure_def,e]
    simp only [grid,Fin.sum_univ_succ,V]

theorem grid_bound (A : Fin m → Vec n) :
    grid A ≤ 14*((List.ofFn A).flatMap rationals).length := by
  rw [grid,flat_length,Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ ↦ row_bound (A i)

structure Payload where
  height : ℕ
  width : ℕ
  entries : Fin height → Fin width → WordReduce.Fields
  rhs : Fin height → WordReduce.Fields

def parse : ReadSystem.Parser Payload := fun xs ↦ do
  let (a,ys,t) ← ReadDigits.nat xs
  let (b,zs,u) ← ReadDigits.nat ys
  let (A,rs,v) ← many (many read b) a zs
  let (c,tail,w) ← many read a rs
  return (⟨a,b,A,c⟩,tail,t+u+v+w)

def payload (s : Input) : Payload :=
  ⟨s.m,s.n,fun i j ↦ data (s.A i j),fun i ↦ data (s.b i)⟩

def ticks (s : Input) :=
  3*s.m.size+2+(3*s.n.size+2)+grid (fun i ↦ s.A i)+rowCost s.b

theorem parse_spec (s : Input) (tail : Bits) :
    parse (s.encode ++ tail) = some (payload s,tail,ticks s) := by
  obtain ⟨m,n,A,b⟩ := s
  simp only [Input.encode,system,List.append_assoc,parse,ReadDigits.nat_spec,
    Option.bind_eq_bind,Option.bind_some,rows,row_spec]
  rfl

theorem linear (s : Input) : ticks s ≤ 14*s.encode.length := by
  have ha := grid_bound (fun i ↦ s.A i)
  have hb := row_bound s.b
  simp only [ticks,Input.encode,system,List.length_append,natural_length]
  omega

def Valid (v : Payload) : Prop :=
  (∀ i j, WordReduce.Valid (v.entries i j)) ∧ ∀ i, WordReduce.Valid (v.rhs i)

theorem valid (s : Input) : Valid (payload s) := by
  constructor
  · intro i j
    obtain ⟨h,_⟩ := represents (s.A i j)
    exact h
  · intro i
    obtain ⟨h,_⟩ := represents (s.b i)
    exact h

def pack (v : Payload) (h : Valid v) : Input :=
  ⟨v.height,v.width,Matrix.of (fun i j ↦ WordReduce.pack (v.entries i j) (h.1 i j)),
    fun i ↦ WordReduce.pack (v.rhs i) (h.2 i)⟩

theorem packed (s : Input) (h : Valid (payload s)) : pack (payload s) h = s := by
  have e (q : ℚ) (hv : WordReduce.Valid (data q)) : WordReduce.pack (data q) hv = q := by
    obtain ⟨_,he⟩ := represents q
    exact he
  obtain ⟨m,n,A,b⟩ := s
  simp only [pack,payload,e]
  rfl

def Encoded (xs : Bits) : Prop := ∃ s : Input, xs = s.encode

def result (xs : Bits) (h : Encoded xs) := (parse xs).get (by
  obtain ⟨s,rfl⟩ := h
  have e := parse_spec s []
  rw [List.append_nil] at e
  rw [e]; rfl)

theorem result_spec (s : Input) (h : Encoded s.encode) :
    result s.encode h = (payload s,[],ticks s) := by
  have e := parse_spec s []
  rw [List.append_nil] at e
  exact Option.get_of_eq_some _ e

def decode (xs : Bits) (h : Encoded xs) : Input × ℕ :=
  let z := result xs h
  (pack z.1 (by
    obtain ⟨s,rfl⟩ := h
    simp only [z,result_spec]
    exact valid s),z.2.2)

theorem certified (s : Input) :
    decode s.encode ⟨s,rfl⟩ = (s,ticks s) ∧ ticks s ≤ 14*s.encode.length := by
  refine ⟨?_,linear s⟩
  have e := result_spec s ⟨s,rfl⟩
  have he : ∀ v : Payload × Bits × ℕ, v = (payload s,[],ticks s) →
      ∀ h : Valid v.1, (pack v.1 h,v.2.2) = (s,ticks s) := by
    intro v hv
    subst v
    intro h
    exact Prod.ext (packed s h) rfl
  exact he _ e (by rw [e]; exact valid s)

end FlatnessBits.FieldSystem
