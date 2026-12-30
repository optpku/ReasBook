/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_ReplayPack

/-! Extract the path directly from the stack after the system header.
The dimensions determine the finite code, irrespective of the coefficients. -/
namespace FlatnessBits.PathSlice
open Stream LiftPath QueuePathWriter
variable {k n : ℕ}

def count (k : ℕ) : ℕ → ℕ
  | 0 => 0
  | j+1 => if k = j+1 then 0 else (j+1)*j+(j+1)+count k j

theorem number (p : LiftPath.Path k n) : (fields p).length = count k n := by
  induction p with
  | stop => cases k <;> simp [fields,count]
  | @step j D o p ih =>
    have e (xs : List (Fin j → ℤ)) : (xs.flatMap List.ofFn).length = xs.length*j := by
      induction xs with
      | nil => simp
      | cons a xs ih =>
        rw [List.flatMap_cons,List.length_append,List.length_ofFn,ih,List.length_cons,Nat.succ_mul,
          Nat.add_comm]
    have hk : k ≠ j+1 := Nat.ne_of_lt (Nat.lt_succ_of_le p.dimension)
    rw [fields,List.length_append,List.length_append,e,List.length_ofFn,List.length_ofFn,
      ih,count,if_neg hk]

def code (k n : ℕ) := program (repeatB SwapField.echo (count k n))

theorem code_size (k n : ℕ) : (code k n).length = 9*(count k n)+1 := by
  have e (i a : ℕ) : (repeatB SwapField.echo i a).length = 9*i := by
    induction i generalizing a with
    | zero => rfl
    | succ i ih =>
      rw [repeatB,seqB,List.length_append,ih,show (SwapField.echo a).length = 9 from rfl]
      omega
  rw [code,program,List.length_append,e]
  rfl

theorem machine (p : LiftPath.Path k n) (tail : Bits) :
    run (code k n) (ResidualPath.encode p ++ tail) (1+4*p.size) =
      some (ResidualPath.encode p,1+4*p.size) := by
  have h (z : ℤ) : Reads SwapField.echo (integer z) (integer z) :=
    (copy_bit _).seq (copy_nat _)
  have he := (mapReads h (fields p)).exact_run tail
  rw [number,QueuePathWriter.data,ResidualPath.length,show 1+2*p.size+2*p.size=1+4*p.size by omega] at he
  exact he

def Starts (k n : ℕ) (xs : Bits) :=
  ∃ (p : LiftPath.Path k n) (tail : Bits), xs = ResidualPath.encode p ++ tail

def read (k n : ℕ) (xs : Bits) (h : Starts k n xs) : Bits × ℕ :=
  TotalRun.run (code k n) xs (by
    obtain ⟨p,tail,rfl⟩ := h
    exact ⟨_,_,_,machine p tail⟩)

theorem exact (p : LiftPath.Path k n) (tail : Bits)
    (h : Starts k n (ResidualPath.encode p ++ tail)) :
    read k n (ResidualPath.encode p ++ tail) h = (ResidualPath.encode p,1+4*p.size) :=
  TotalRun.agrees _ (machine p tail)

def assemble (k n : ℕ) (xs bs : Bits) (h : Starts k n xs) :=
  let a := read k n xs h
  WireJoin.left a.1 bs [] a.2

theorem assembled (p : LiftPath.Path k n) (tail : Bits) (z : Fin k → ℤ)
    (h : Starts k n (ResidualPath.encode p ++ tail)) :
    assemble k n (ResidualPath.encode p ++ tail) (vector z) h =
      (ReplayWords.input p z,4*p.size+2*(ReplayWords.input p z).length+4) := by
  simp only [assemble,exact,WireJoin.result,List.reverse_nil,List.nil_append,
    ReplayWords.input,List.length_append]
  congr 1
  omega

def Valid (k n : ℕ) (xs bs : Bits) := ∃ (p : LiftPath.Path k n) (tail : Bits)
  (z : Fin k → ℤ), xs = ResidualPath.encode p ++ tail ∧ bs = vector z

theorem starts {xs bs : Bits} (h : Valid k n xs bs) : Starts k n xs := by
  obtain ⟨p,tail,z,hp,_⟩ := h
  exact ⟨p,tail,hp⟩

theorem legal {xs bs : Bits} (h : Valid k n xs bs) :
    ReplayPack.Valid k n (assemble k n xs bs (starts h)).1 := by
  obtain ⟨p,tail,z,rfl,rfl⟩ := h
  rw [assembled]
  exact ⟨p,z,rfl⟩

def replay (k n : ℕ) (xs bs : Bits) (h : Valid k n xs bs) : Bits × ℕ :=
  let a := assemble k n xs bs (starts h)
  let b := ReplayPack.run k n a.1 (legal h)
  (b.1,a.2+b.2)

open Polynomial
theorem certified (p : LiftPath.Path k n) (tail : Bits) (z : Fin k → ℤ)
    (h : Valid k n (ResidualPath.encode p ++ tail) (vector z)) :
    ∃ t, replay k n (ResidualPath.encode p ++ tail) (vector z) h = (vector (p.apply z),t) ∧
      (vector (p.apply z)).length < t ∧
      t ≤ (4*X+4+ReplayPack.budget n).eval (ReplayWords.input p z).length := by
  obtain ⟨u,hu,hl,hb⟩ := ReplayPack.certified p z ⟨p,z,rfl⟩
  let i := 4*p.size+2*(ReplayWords.input p z).length+4
  refine ⟨i+u,?_,hl.trans_le (Nat.le_add_left _ _),?_⟩
  · have go : ∀ v : Bits × ℕ, v = (ReplayWords.input p z,i) →
        ∀ hv : ReplayPack.Valid k n v.1,
        let a := ReplayPack.run k n v.1 hv
        (a.1,v.2+a.2) = (vector (p.apply z),i+u) := by
      intro v he;subst v;intro hv
      simp only [hu]
    exact go _ (assembled p tail z _) (legal h)
  · rw [eval_add,eval_add,eval_mul,eval_X,eval_ofNat]
    have he := ReplayWords.length p z
    rw [ReplayWords.size] at he
    unfold i
    omega

end FlatnessBits.PathSlice
