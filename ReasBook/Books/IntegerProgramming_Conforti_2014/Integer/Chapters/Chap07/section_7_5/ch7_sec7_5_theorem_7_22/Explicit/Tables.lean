/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap07.section_7_5.ch7_sec7_5_theorem_7_22.Explicit.Output

/-! Dense input and call tables. A natural field is a unary width terminated
by zero followed by that many binary digits. Rational fields have a sign and
two natural fields. Dimensions precede each block of row records. -/
namespace Explicit722
open EncodingSize EllipsoidCut EllipsoidCut.Grid
variable {m n : ℕ}

def field (x : ℕ) : List Bool :=
  List.replicate x.size true ++ false :: List.ofFn (fun i : Fin x.size => x.testBit i.val)

def pair (x : ℚ) := decide (x.num < 0) :: (field x.num.natAbs ++ field x.den)

def block (v : Vec n) := (List.ofFn (fun i => pair (v i))).flatten

lemma field_len (x : ℕ) : (field x).length = 2*x.size+1 := by
  simp [field]; omega

lemma pair_len (x : ℚ) : (pair x).length = 2*rational x + 1 := by
  simp [pair,field_len]; omega

lemma block_len (v : Vec n) : (block v).length = 2*rationalVector v + n := by
  simp only [block,List.length_flatten,List.map_ofFn,List.sum_ofFn,Function.comp_apply,
    pair_len,Finset.sum_add_distrib,← Finset.mul_sum,rationalVector]
  simp

def packet : Option (Vector ℚ n) → List Bool
  | none => [false]
  | some x => true :: block x.get

lemma packet_len (v : Option (Vec n)) :
    (packet (freeze v)).length ≤ 1 + 2*payload v + n := by
  cases v <;> simp [packet,freeze,payload,block_len]

structure Rows (m n : ℕ) where
  data : Vector (Vector ℚ n) m
  rhs : Vector ℚ m

namespace Rows

def pack (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ) : Rows m n :=
  ⟨Vector.ofFn (fun i => Vector.ofFn (A i)), Vector.ofFn b⟩

def A (u : Rows m n) : Matrix (Fin m) (Fin n) ℚ :=
  Matrix.of (fun i j => (u.data.get i).get j)
def b (u : Rows m n) := u.rhs.get

@[simp] lemma pack_A (F : Matrix (Fin m) (Fin n) ℚ) (g : Fin m → ℚ) : (pack F g).A = F := by
  ext; simp [A,pack]
@[simp] lemma pack_b (F : Matrix (Fin m) (Fin n) ℚ) (g : Fin m → ℚ) : (pack F g).b = g := by
  ext; simp [b,pack]

def encode (u : Rows m n) : List Bool :=
  field m ++ field n ++ (List.ofFn fun i => block (u.A i) ++ pair (u.b i)).flatten

def header (m n : ℕ) := (2*m.size+1) + (2*n.size+1)
def frame (m n L : ℕ) := header m n + (2*L + m*(n+1))

lemma encode_len (u : Rows m n) : u.encode.length = frame m n (length u.A u.b) := by
  simp only [encode,List.length_append,field_len,List.length_flatten,List.map_ofFn,List.sum_ofFn,
    Function.comp_apply,block_len,pair_len,frame,header,length,
    UniformEllipsoidAlgorithm.rational_linear_system_encoding_size,
    UniformEllipsoidAlgorithm.rational_matrix_encoding_size,Finset.sum_add_distrib,
    ← Finset.mul_sum, rationalVector_eq_sum, Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    smul_eq_mul]
  ring

def count (m n bits : ℕ) := (bits-header m n-m*(n+1))/2

lemma count_encode (u : Rows m n) : count m n u.encode.length = length u.A u.b := by
  rw [encode_len,count,frame]
  omega

/-- The shift is evaluated once. Each sign row has just one nonzero
coefficient, but the materialized table includes all zeros. -/
def extend (u : Rows m n) (H : ℕ) : Rows (n+n+m) n :=
  let rhs : ℚ := ((1:ℕ) <<< H : ℕ)
  pack (Matrix.of (Fin.append (Homogeneous.signs n) (fun i => u.A i)))
    (Fin.append (fun _ => rhs) u.b)

lemma extend_A (u : Rows m n) (H : ℕ) : (u.extend H).A = Truncate.matrix u.A := by
  simp only [extend,pack_A,Truncate.matrix]

lemma extend_b (u : Rows m n) (H : ℕ) : (u.extend H).b = Truncate.right H u.b := by
  simp [extend,Truncate.right,Nat.shiftLeft_eq]

lemma region (u : Rows m n) (H : ℕ) :
    rational_matrix_polyhedron (u.extend H).A (u.extend H).b =
      Truncate.region (rational_matrix_polyhedron u.A u.b) H := by
  rw [extend_A,extend_b,Truncate.region_eq]

lemma extend_length (u : Rows m n) (H : ℕ) :
    length (u.extend H).A (u.extend H).b ≤ length u.A u.b + (n+n)*(n*25+(H+3)) := by
  have hrow (i : Fin (n+n)) : rationalVector (Homogeneous.signs n i) ≤ n*25 :=
    vec_le (Homogeneous.sign_bits i)
  have ha := Finset.sum_le_sum (s:=Finset.univ) fun i _ => hrow i
  have hb := Truncate.power_width H
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul] at ha
  rw [extend_A,extend_b]
  unfold length UniformEllipsoidAlgorithm.rational_linear_system_encoding_size
    UniformEllipsoidAlgorithm.rational_matrix_encoding_size
  rw [rationalVector_eq_sum (Truncate.right (n:=n) H u.b),Fin.sum_univ_add (a:=n+n) (b:=m),
    Fin.sum_univ_add (a:=n+n) (b:=m)]
  have hh (i : Fin (n+n+m)) : Truncate.matrix u.A i =
      Fin.append (Homogeneous.signs n) (fun j => u.A j) i := rfl
  simp only [hh,Truncate.right,Fin.append_left,Fin.append_right,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul]
  rw [rationalVector_eq_sum u.b,Nat.mul_add (n+n)]
  have := Nat.mul_le_mul_left (n+n) hb
  omega

end Rows
end Explicit722
