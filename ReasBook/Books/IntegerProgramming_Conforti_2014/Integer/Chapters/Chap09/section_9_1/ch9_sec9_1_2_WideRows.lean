/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_WideSigned

namespace FlatnessBits.WideRows
open ReadSystem Binary EncodingSize
variable {n k : ℕ}
def price (r : Bits) (n s : ℕ) := (2*r.length+2)*n + 2*s

theorem batch {α β : Type} (read : Parser β) (put : α → Bits) (out : α → β)
    (size : α → ℕ) (r : Bits) (c : ℕ)
    (h : ∀ a ys, size a ≤ r.length →
      read (put a ++ ys) = some (out a,ys,price r c (size a)))
    (v : Fin n → α) (tail : Bits) (hv : (∑ i, size (v i)) ≤ r.length) :
    many read n ((List.ofFn v).flatMap put ++ tail) =
      some (out ∘ v,tail,price r (n*c) (∑ i, size (v i))) := by
  induction n generalizing tail with
  | zero =>
    have e : (Fin.elim0 : Fin 0 → β) = out ∘ v := Subsingleton.elim _ _
    simp [many,e,price]
  | succ n ih =>
    let w := Fin.tail v
    have s : (∑ i, size (v i)) = size (v 0) + ∑ i, size (w i) := Fin.sum_univ_succ _
    rw [s] at hv
    have a : size (v 0) ≤ r.length := by omega
    have b : (∑ i, size (w i)) ≤ r.length := by omega
    have e : Fin.cons (out (v 0)) (out ∘ w) = out ∘ v := Fin.cons_self_tail (out ∘ v)
    have u : price r c (size (v 0)) + price r (n*c) (∑ i, size (w i)) =
        price r ((n+1)*c) (∑ i, size (v i)) := by rw [s];unfold price;ring
    rw [List.ofFn_succ,List.flatMap_cons,List.append_assoc,many]
    change ((read (put (v 0) ++ ((List.ofFn w).flatMap put ++ tail))).bind _) = _
    rw [h _ _ a]
    simp only [Option.bind_eq_bind,Option.bind_some,ih w tail b,e,u,Option.pure_def]

def vec (r : Bits) (n : ℕ) := many (WideSigned.read r) n
def words (r : Bits) (z : Fin n → ℤ) := word r.length ∘ z

theorem vector_spec (r : Bits) (z : Fin n → ℤ) (ys : Bits) (h : integerVector z ≤ r.length) :
    vec r n (vector z ++ ys) = some (words r z,ys,price r n (integerVector z)) := by
  have hc (a : ℤ) (tail : Bits) (ha : EncodingSize.integer a ≤ r.length) :
      WideSigned.read r (FlatnessBits.integer a ++ tail) =
        some (word r.length a,tail,price r 1 (EncodingSize.integer a)) := by
    rw [(WideSigned.field a r tail ha).1,price,integer_eq,WideSigned.ticks]
    congr 3
    omega
  simpa only [Nat.mul_one] using batch _ _ _ _ _ _ hc z ys h

def mat (r : Bits) (n k : ℕ) := many (vec r k) n

theorem matrix_spec (r : Bits) (D : Matrix (Fin (n+1)) (Fin n) ℤ)
    (ys : Bits) (h : RestoreSize.matrixSize D ≤ r.length) :
    mat r (n+1) n (ResidualPath.rows D ++ ys) =
      some (fun i ↦ words r (D i),ys,price r ((n+1)*n) (RestoreSize.matrixSize D)) :=
  batch _ _ _ _ _ _ (vector_spec (n:=n) r) (fun i ↦ D i) ys h

theorem bounded (r : Bits) {n s : ℕ} (h : n ≤ s) :
    price r n s ≤ (2*r.length+4)*s := by
  rw [price,show 2*r.length+4 = 2*r.length+2+2 by omega,Nat.add_mul (2*r.length+2) 2 s]
  exact Nat.add_le_add_right (Nat.mul_le_mul_left _ h) _

theorem matrix_count (D : Matrix (Fin (n+1)) (Fin n) ℤ) :
    (n+1)*n ≤ RestoreSize.matrixSize D := by
  calc
    _ = ∑ _i : Fin (n+1), n := by simp
    _ ≤ _ := Finset.sum_le_sum fun i _ ↦ RestoreSize.dimension_le (D i)

end FlatnessBits.WideRows
