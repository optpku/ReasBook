/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch21.Remark_21_3_2_AksCongruence
public import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Polynomial.Degree.Operations

@[expose] public section

namespace AKS.IntProgram.Cyclic

open Polynomial

noncomputable section

abbrev CongruenceIdeal (n r : ℕ) : Ideal (Polynomial (ZMod n)) :=
  Ideal.span ({X^r-1} : Set (Polynomial (ZMod n)))

abbrev CongruenceRing (n r : ℕ) := Polynomial (ZMod n) ⧸ CongruenceIdeal n r

abbrev quotient (n r : ℕ) := Ideal.Quotient.mk (CongruenceIdeal n r)

def canonicalPolynomial {n r : ℕ} (v : Fin r → ℕ) : Polynomial (ZMod n) :=
  ∑ k : Fin r, C (v k : ZMod n) * X^(k : ℕ)

def interpret {n r : ℕ} (v : Fin r → ℕ) : CongruenceRing n r :=
  quotient n r (canonicalPolynomial v)

def shift {r : ℕ} (hr : 0 < r) (e : ℕ) : Fin r :=
  ⟨e % r, Nat.mod_lt e hr⟩

def addAt (n : ℕ) {r : ℕ} (k : Fin r) (v : Fin r → ℕ) (x : ℕ) : Fin r → ℕ :=
  fun i => (v i + if i = k then x else 0) % n

theorem quotient_power_period (n r : ℕ) :
    (quotient n r (X : Polynomial (ZMod n)))^r = 1 := by
  rw [← map_pow, ← (quotient n r).map_one]
  exact Ideal.Quotient.eq.mpr (Ideal.subset_span (Set.mem_singleton _))

theorem quotient_power_mod (n r e : ℕ) :
    (quotient n r (X : Polynomial (ZMod n)))^(e % r) =
      (quotient n r (X : Polynomial (ZMod n)))^e := by
  nth_rw 2 [← Nat.mod_add_div e r]
  rw [pow_add,pow_mul,quotient_power_period,one_pow,mul_one]

theorem cast_mod_zmod (n x : ℕ) : ((x % n : ℕ) : ZMod n) = x := by
  exact (ZMod.natCast_eq_natCast_iff _ _ _).2 (by simp [Nat.ModEq])

theorem interpret_addAt {n r : ℕ} (v : Fin r → ℕ) (i : Fin r) (x : ℕ) :
    interpret (n:=n) (addAt n i v x) =
      interpret v + quotient n r (C (x : ZMod n) * X^(i : ℕ)) := by
  simp only [interpret,canonicalPolynomial,addAt,cast_mod_zmod,Nat.cast_add,add_mul,
    Finset.sum_add_distrib,map_add]
  congr 1
  congr 1
  rw [show (∑ k : Fin r, C ((if k = i then x else 0 : ℕ) : ZMod n)*X^(k : ℕ)) =
      ∑ k : Fin r, if k = i then C (x : ZMod n) * X^(k : ℕ) else 0 by
        apply Finset.sum_congr rfl
        intro k hk
        by_cases h : k = i <;> simp [h]]
  simp

theorem quotient_pair_product {n r : ℕ} (rPos : 0 < r) (a b : Fin r) (x y : ℕ) :
    quotient n r (C ((x*y : ℕ) : ZMod n)*X^((shift rPos ((a:ℕ)+(b:ℕ))) : ℕ)) =
      quotient n r (C (x : ZMod n) * X^(a : ℕ)) *
      quotient n r (C (y : ZMod n) * X^(b : ℕ)) := by
  simp only [shift,map_mul,map_pow,Nat.cast_mul,quotient_power_mod,pow_add]
  ac_rfl

theorem addAt_values {n r : ℕ} (nPos : 0 < n) (k : Fin r) (v : Fin r → ℕ) (x : ℕ)
    (vFits : ∀ i, v i < n) :
    addAt n k v x k = (v k + x)%n ∧
      (∀ i, i ≠ k → addAt n k v x i = v i) ∧ ∀ i, addAt n k v x i < n := by
  exact ⟨by simp [addAt],fun i hi => by simp [addAt,hi,Nat.mod_eq_of_lt (vFits i)],
    fun i => Nat.mod_lt _ nPos⟩

theorem interpret_zero (n r : ℕ) : interpret (n:=n) (fun _ : Fin r => 0) = 0 := by
  simp [interpret,canonicalPolynomial]

theorem interpret_binaryLoop {n r : ℕ} (rPos : 0 < r)
    (a b : Fin r → ℕ) (sites : List (Fin r × Fin r)) (v : Fin r → ℕ) :
    interpret (n:=n) (sites.foldl (fun cur (i,j) =>
      addAt n (shift rPos ((i:ℕ)+(j:ℕ))) cur (a i * b j)) v) =
      interpret v + (sites.map fun (i,j) =>
        quotient n r (C (a i : ZMod n)*X^(i:ℕ)) *
        quotient n r (C (b j : ZMod n)*X^(j:ℕ))).sum := by
  induction sites generalizing v with
  | nil => simp
  | cons pair rest ih =>
    obtain ⟨i,j⟩ := pair
    simp only [List.foldl_cons,List.map_cons,List.sum_cons,ih,interpret_addAt,
      quotient_pair_product,add_assoc]

def multiplicationSites (r : ℕ) : List (Fin r × Fin r) :=
  (List.finRange r).flatMap (fun i => (List.finRange r).map (fun j => (i,j)))

def cyclicMultiply {n r : ℕ} (rPos : 0 < r)
    (a b : Fin r → ℕ) : Fin r → ℕ :=
  (multiplicationSites r).foldl (fun cur (i,j) =>
    addAt n (shift rPos ((i:ℕ)+(j:ℕ))) cur (a i*b j)) (fun _ => 0)

private theorem finRange_sum {r : ℕ} {M : Type*} [AddCommMonoid M] (f : Fin r → M) :
    ((List.finRange r).map f).sum = ∑ i : Fin r, f i := by
  rw [← List.sum_toFinset f (List.nodup_finRange r),List.toFinset_finRange]

private theorem matrix_sum {r : ℕ} {M : Type*} [AddCommMonoid M]
    (x : List (Fin r)) (f : Fin r → Fin r → M) :
    ((x.flatMap (fun i => (List.finRange r).map (fun j => (i,j)))).map
      (fun (i,j) => f i j)).sum = (x.map fun i => ∑ j : Fin r, f i j).sum := by
  induction x with
  | nil => rfl
  | cons i rest ih =>
    rw [List.flatMap_cons,List.map_append,List.sum_append,ih,List.map_cons,List.sum_cons]
    congr 1
    rw [List.map_map]
    exact finRange_sum _

theorem interpret_cyclicMultiply {n r : ℕ} (rPos : 0 < r) (a b : Fin r → ℕ) :
    interpret (n:=n) (cyclicMultiply (n:=n) rPos a b) =
      interpret (n:=n) a * interpret (n:=n) b := by
  rw [cyclicMultiply,interpret_binaryLoop,interpret_zero,zero_add,multiplicationSites,
    matrix_sum (List.finRange r) (fun i j =>
      quotient n r (C (a i : ZMod n)*X^(i:ℕ)) *
      quotient n r (C (b j : ZMod n)*X^(j:ℕ))),finRange_sum]
  simp [interpret,canonicalPolynomial,map_sum,Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]

theorem canonical_coeff {n r : ℕ} (v : Fin r → ℕ) (k : Fin r) :
    (canonicalPolynomial (n:=n) v).coeff k = (v k : ZMod n) := by
  rw [canonicalPolynomial,finsetSum_coeff,Finset.sum_eq_single k]
  · simp
  · intro i _ hi
    simp [show k.val ≠ i.val by
      intro eq
      exact hi (Fin.ext eq.symm)]
  · simp

theorem canonical_small {n r : ℕ} (rPos : 0 < r) (v : Fin r → ℕ) :
    (canonicalPolynomial (n:=n) v).natDegree < r := by
  apply Nat.lt_of_le_pred rPos
  rw [natDegree_le_iff_coeff_eq_zero]
  intro k hk
  rw [canonicalPolynomial,finsetSum_coeff]
  apply Finset.sum_eq_zero
  intro i _
  have below : i.val < r := i.isLt
  have above : r ≤ k := by rw [Nat.pred_eq_sub_one] at hk; omega
  simp [show k ≠ i.val by omega]

theorem interpret_injective {n r : ℕ} (rPos : 0 < r) (nLarge : 1 < n)
    (a b : Fin r → ℕ) (aBound : ∀ i, a i < n) (bBound : ∀ i, b i < n)
    (eq : interpret (n:=n) a = interpret (n:=n) b) : a=b := by
  letI : Fact (1<n) := ⟨nLarge⟩
  let p := canonicalPolynomial (n:=n) a
  let q := canonicalPolynomial (n:=n) b
  have hdiv : (X^r-1 : Polynomial (ZMod n)) ∣ p-q :=
    Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp eq)
  have pq : p=q := by
    by_contra h
    have small : (p-q).natDegree < r :=
      (natDegree_sub_le _ _).trans_lt
        (max_lt_iff.mpr ⟨canonical_small rPos a,canonical_small rPos b⟩)
    obtain ⟨f,hf⟩ := hdiv
    have fnz : f≠0 := by
      rintro rfl
      exact h (sub_eq_zero.mp (by simpa using hf))
    have monic : (X^r-1 : Polynomial (ZMod n)).Monic := by
      simpa using (monic_X_pow_sub_C (1 : ZMod n) (show r≠0 by omega))
    have degree : (X^r-1 : Polynomial (ZMod n)).natDegree = r := by
      simpa using (natDegree_X_pow_sub_C (R:=ZMod n) (n:=r) (r:=1))
    rw [hf,monic.natDegree_mul' fnz,degree] at small
    omega
  funext i
  have c := congrArg (fun g : Polynomial (ZMod n) => g.coeff i) pq
  change (canonicalPolynomial (n:=n) a).coeff i = (canonicalPolynomial (n:=n) b).coeff i at c
  rw [canonical_coeff,canonical_coeff,ZMod.natCast_eq_natCast_iff] at c
  simpa [Nat.ModEq,Nat.mod_eq_of_lt (aBound i),Nat.mod_eq_of_lt (bBound i)] using c

def polynomialPair (n : ℕ) {r : ℕ} (rPos : 0 < r) (e j : ℕ) : Fin r → ℕ :=
  addAt n (shift rPos e) (addAt n (shift rPos 0) (fun _ => 0) j) 1

theorem interpret_polynomialPair {n r : ℕ} (rPos : 0 < r) (e j : ℕ) :
    interpret (n:=n) (polynomialPair n rPos e j) = quotient n r (X^e + C (j : ZMod n)) := by
  rw [polynomialPair,interpret_addAt,interpret_addAt,interpret_zero,zero_add]
  simp [shift,map_add,map_pow,quotient_power_mod,add_comm]

theorem prefix_exponent_step (n i : ℕ) :
    n / 2^i = 2 * (n / 2^(i+1)) + ((n / 2^i)%2) := by
  have eq := Nat.mod_add_div (n/2^i) 2
  rw [Nat.div_div_eq_div_mul, ← pow_succ] at eq
  omega

end

end AKS.IntProgram.Cyclic
