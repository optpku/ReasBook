/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_ResidualPath
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_QueuePrepend

/-! A queue word contains complete residual systems, all affine
substitutions and the ellipsoid bits. Parsing the first record leaves
the suffix untouched. Bounds concern the executed readers and writer.
Assembly, fuel setup and conversion of the digit lists remain host work. -/
namespace FlatnessBits.ResidualStorage
open LiftPath BranchTape ReadSystem
variable {k : ℕ}

def record (r : Residual k) :=
  r.s.encode ++ ResidualPath.encode r.path ++ ResidualFrame.pack r.ellipsoid

def parse (k : ℕ) : Parser (Residual k) := fun xs ↦ do
  let (s,ys,t) ← ReadSystem.parse xs
  let (p,zs,u) ← ResidualPath.parse s.n k ys
  let (e,tail,v) ← ResidualFrame.parse zs
  return (⟨s,e,p⟩,tail,t+u+v)

theorem reads (k : ℕ) : Reads (parse k) record := by
  intro r tail
  obtain ⟨t,ht,hb⟩ := parse_spec r.s
    (ResidualPath.encode r.path ++ (ResidualFrame.pack r.ellipsoid ++ tail))
  obtain ⟨u,hu,hc⟩ := ResidualPath.reads _ _ r.path (ResidualFrame.pack r.ellipsoid ++ tail)
  refine ⟨t+u+(3*r.ellipsoid.elim 0 List.length+4),?_,?_⟩
  · simp only [record,List.append_assoc,parse,ht,Option.bind_eq_bind,Option.bind_some,
      hu,ResidualFrame.exact,Option.pure_def]
  · rw [record,List.length_append,List.length_append,ResidualFrame.length]
    omega

def factor (k : ℕ) := 2*k.size+5

theorem record_length (r : Residual k) :
    (record r).length ≤ factor k * (r.costSize + 1) := by
  have he := (size_bounds r.s.A r.s.b).2
  have hn := Nat.size_le_size r.path.dimension
  rw [record,List.length_append,List.length_append,ResidualPath.length,
    ResidualFrame.length,SystemReader.Input.encode,Residual.costSize,factor,Nat.mul_add,
    Nat.mul_one,Nat.add_mul]
  omega

theorem nonempty (r : Residual k) (tail : Bits) : record r ++ tail ≠ [] := by
  intro h
  have he := congrArg List.length h
  simp only [List.length_append,record,ResidualFrame.length,List.length_nil] at he
  omega

def encode (rs : Queue k) := rs.flatMap record

theorem length (rs : Queue k) : (encode rs).length ≤ factor k * storage rs := by
  induction rs with
  | nil => exact Nat.zero_le _
  | cons r rs ih =>
    rw [show encode (r :: rs) = record r ++ encode rs from rfl,List.length_append,cons,
      Nat.add_right_comm,Nat.mul_add]
    exact Nat.add_le_add (record_length r) ih

theorem head (r : Residual k) (rs : Queue k) :
    ∃ t, parse k (encode (r :: rs)) = some (r,encode rs,t) ∧
      t ≤ 2 * factor k * storage (r :: rs) := by
  obtain ⟨t,ht,hb⟩ := reads k r (encode rs)
  refine ⟨t,ht,hb.trans ?_⟩
  rw [Nat.mul_assoc]
  refine Nat.mul_le_mul_left _ ((record_length r).trans (Nat.mul_le_mul_left _ ?_))
  rw [cons]
  omega

def store (ts : Queue k) (suffix : Bits) := QueuePrepend.push (encode ts) suffix

def debit (ts rs : Queue k) := 3*(encode ts).length+2*(encode rs).length+3

theorem stored (ts rs : Queue k) :
    store ts (encode rs) = (encode (ts ++ rs),debit ts rs) := by
  simp [store,encode,QueuePrepend.result,debit]

theorem charge (ts rs : Queue k) :
    debit ts rs ≤ 3 * factor k * storage (ts ++ rs) + 3 := by
  have h := length (ts ++ rs)
  rw [show encode (ts ++ rs) = encode ts ++ encode rs by simp [encode],List.length_append] at h
  rw [debit,Nat.mul_assoc]
  omega

theorem injective (k : ℕ) : Function.Injective (@encode k) := by
  intro rs
  induction rs with
  | nil =>
    intro ts h
    cases ts with
    | nil => rfl
    | cons r ts => exact (nonempty r (encode ts) h.symm).elim
  | cons r rs ih =>
    intro ts h
    cases ts with
    | nil => exact (nonempty r (encode rs) h).elim
    | cons t ts =>
      obtain ⟨_,hr,_⟩ := head r rs
      obtain ⟨_,ht,_⟩ := head t ts
      rw [h,ht] at hr
      obtain ⟨e,f⟩ := Prod.mk.inj (Option.some.inj hr)
      rw [e,ih (Prod.mk.inj f).1.symm]

end FlatnessBits.ResidualStorage
