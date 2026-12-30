/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_WideRows

/-! Exercise 9.10 equation (9.9). Intermediates remain at the same width.
The dimensions fix the nesting. The matrices, offsets and point are read
from a single tape. No integer view is needed in the affine recursion. -/
namespace FlatnessBits.ReplayWords
open LiftPath Binary WideRows ReadSystem
variable {n k : ℕ}

def index (n : ℕ) (xs : List Bits) : Option (Fin n → Bits) :=
  if h : xs.length = n then some (fun i ↦ xs.get (Fin.cast h.symm i)) else none

theorem tabulate (x : Fin n → Bits) : index n (List.ofFn x) = some x := by
  rw [index,dif_pos List.length_ofFn]
  congr 1
  funext i
  rw [List.get_ofFn];rfl

def read (k : ℕ) (r : Bits) : (n : ℕ) → Parser (Fin n → Bits)
  | 0 => if k = 0 then vec r 0 else fun _ ↦ none
  | n+1 => fun xs ↦
    if k = n+1 then vec r (n+1) xs
    else do
      let (d,ys,t) ← mat r (n+1) n xs
      let (o,zs,u) ← vec r (n+1) ys
      let (p,bs,v) ← read k r n zs
      let (out,w) ← affine d o p
      let z ← index (n+1) out
      return (z,bs,t+u+v+w)

def input (p : LiftPath.Path k n) (z : Fin k → ℤ) : Bits := ResidualPath.encode p ++ vector z
def size (p : LiftPath.Path k n) (z : Fin k → ℤ) := p.size + EncodingSize.integerVector z

theorem length (p : LiftPath.Path k n) (z : Fin k → ℤ) : (input p z).length = 2*size p z := by
  rw [input,List.length_append,ResidualPath.length,RestoreSize.vector_bits,size,Nat.mul_add]

def cost (r : Bits) (z : Fin k → ℤ) : {n : ℕ} → LiftPath.Path k n → ℕ
  | _, .stop => price r k (EncodingSize.integerVector z)
  | n+1, .step D o p =>
    price r ((n+1)*n) (RestoreSize.matrixSize D) +
      price r (n+1) (EncodingSize.integerVector o) +
      cost r z p + affineCost (n+1) n r.length

theorem execution (p : LiftPath.Path k n) (z : Fin k → ℤ) (r tail : Bits)
    (h : size p z ≤ r.length) :
    read k r n (input p z ++ tail) =
      some (words r (p.apply z),tail,cost r z p) := by
  induction p with
  | stop =>
    have e : read k r k = vec r k := by cases k <;> simp [read]
    rw [e]
    simpa only [size,Path.size,Nat.zero_add] using
      vector_spec r z tail (by simpa only [size,Path.size,Nat.zero_add] using h)
  | @step j D o p ih =>
    have hk : k ≠ j+1 := Nat.ne_of_lt (Nat.lt_succ_of_le p.dimension)
    have hs : size (.step D o p) z =
        RestoreSize.matrixSize D + EncodingSize.integerVector o + size p z := by
      simp only [size,Path.size,Nat.add_assoc]
    rw [hs] at h
    have hd : RestoreSize.matrixSize D ≤ r.length := by omega
    have ho : EncodingSize.integerVector o ≤ r.length := by omega
    have hp : size p z ≤ r.length := by omega
    have hi : input (.step D o p) z ++ tail =
        ResidualPath.rows D ++ (vector o ++ (input p z ++ tail)) := by
      simp only [input,ResidualPath.encode,List.append_assoc]
    have ha : affine (fun i ↦ words r (D i)) (words r o) (words r (p.apply z)) =
        some (List.ofFn (words r (Path.apply (.step D o p) z)),affineCost (j+1) j r.length) :=
      affine_word _ _ _ _
    simp only [hi,read,if_neg hk,matrix_spec _ _ _ hd,
      Option.bind_eq_bind,Option.bind_some,vector_spec _ _ _ ho,ih hp,ha,tabulate,
      cost,Option.pure_def]

theorem bound (p : LiftPath.Path k n) (z : Fin k → ℤ) (r : Bits) :
    cost r z p ≤ (2*r.length+4)*size p z + n*(n*(n*termCost r.length)) := by
  induction p with
  | stop =>
    rw [cost,size,Path.size,Nat.zero_add]
    exact (bounded r (RestoreSize.dimension_le z)).trans (Nat.le_add_right _ _)
  | @step j D o p ih =>
    have hd := bounded r (matrix_count D)
    have ho := bounded r (RestoreSize.dimension_le o)
    have ha : j*(j*(j*termCost r.length)) + affineCost (j+1) j r.length ≤
        (j+1)*((j+1)*((j+1)*termCost r.length)) := by
      rw [Nat.succ_mul j ((j+1)*((j+1)*termCost r.length))]
      unfold affineCost
      gcongr <;> omega
    rw [cost,size,Path.size, Nat.add_assoc (RestoreSize.matrixSize D + _) p.size,
      Nat.mul_add (2*r.length+4), Nat.mul_add (2*r.length+4)]
    unfold size at ih
    omega

end FlatnessBits.ReplayWords
