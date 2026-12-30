/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_ResidualAnswer

/-! Encode the affine data of (9.9) in the order in which a
reconstruction path is stored. Its two dimensions determine the
number of matrices and their shapes, even at dimension zero. -/
namespace FlatnessBits.ResidualPath
open LiftPath ReadSystem
variable {k n : ℕ}

def rows (D : Matrix (Fin (n + 1)) (Fin n) ℤ) :=
  (List.ofFn (fun i ↦ D i)).flatMap vector

theorem rows_length (D : Matrix (Fin (n + 1)) (Fin n) ℤ) :
    (rows D).length = 2 * RestoreSize.matrixSize D := by
  rw [rows,flat_length,RestoreSize.matrixSize,Finset.mul_sum]
  exact Finset.sum_congr rfl (fun i _ ↦ RestoreSize.vector_bits (D i))

def encode : {j : ℕ} → LiftPath.Path k j → Bits
  | _, .stop => []
  | _, .step D o rest => rows D ++ vector o ++ encode rest

theorem length (p : LiftPath.Path k n) : (encode p).length = 2*p.size := by
  induction p with
  | stop => rfl
  | step D o r ih =>
    rw [encode,List.length_append,List.length_append,rows_length,
      RestoreSize.vector_bits,ih,Path.size]
    omega

def parse (k : ℕ) : (n : ℕ) → Parser (LiftPath.Path k n)
  | 0 => fun xs ↦ if h : k = 0 then some (h ▸ (Path.stop : LiftPath.Path k k),xs,0) else none
  | n+1 => fun xs ↦
    if h : k = n+1 then some (h ▸ (Path.stop : LiftPath.Path k k),xs,0)
    else do
      let (d,ys,t) ← many (many ReadDigits.int n) (n + 1) xs
      let (o,zs,u) ← many ReadDigits.int (n + 1) ys
      let (p,bs,v) ← parse k n zs
      return (.step (Matrix.of d) o p,bs,t+u+v)

theorem integers (n : ℕ) : Reads (many ReadDigits.int n) (@vector n) := by
  apply many_spec (put := integer)
  intro i tail
  refine ⟨_,ReadDigits.int_spec i tail,?_⟩
  rw [integer,List.length_cons,natural_length]
  omega

theorem reads (k n : ℕ) : Reads (parse k n) encode := by
  intro p tail
  induction p generalizing tail with
  | stop =>
    cases k with
    | zero => exact ⟨0,rfl,le_rfl⟩
    | succ n => exact ⟨0,by simp [parse,encode],le_rfl⟩
  | @step j D o r ih =>
    have h : k ≠ j+1 := Nat.ne_of_lt (Nat.lt_succ_of_le r.dimension)
    obtain ⟨t,ht,ht'⟩ := many_spec (integers j) (j + 1) (fun i ↦ D i)
      (vector o ++ (encode r ++ tail))
    obtain ⟨u,hu,hu'⟩ := integers (j + 1) o (encode r ++ tail)
    obtain ⟨v,hv,hv'⟩ := ih tail
    change t ≤ 2*(rows D).length at ht'
    refine ⟨t+u+v,?_,?_⟩
    · simp only [encode,rows,List.append_assoc,parse,dif_neg h,
        Option.bind_eq_bind,ht,hu,hv,Option.bind_some]
      rfl
    · rw [encode,List.length_append,List.length_append]
      omega

end FlatnessBits.ResidualPath
