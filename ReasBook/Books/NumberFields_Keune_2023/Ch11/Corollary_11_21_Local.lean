/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch11.Theorem_11_19_Lifting
public import Mathlib.RingTheory.TensorProduct.Quotient
public import Mathlib.Data.Fintype.Pigeonhole
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.RingTheory.DedekindDomain.IntegralClosure

@[expose] public noncomputable section
open IsLocalRing Polynomial
namespace NFLift
set_option backward.isDefEq.respectTransparency false

set_option maxHeartbeats 1000000 in
lemma idemp_pow {R : Type*} [CommRing R] [Finite R] (x : R) :
    ∃ n : ℕ, 0 < n ∧ (x ^ n)^2 = x ^ n := by
  obtain ⟨i,j,hne,he⟩ := Finite.exists_ne_map_eq_of_infinite (fun i : ℕ => x^i)
  have aux (a b : ℕ) (hab : a < b) (h : x^a = x^b) :
      ∃ n : ℕ, 0 < n ∧ (x ^ n)^2 = x ^ n := by
    let d := b-a
    let n := (a+1)*d
    have hd : 0 < d := Nat.sub_pos_of_lt hab
    have hn : a < n := lt_of_lt_of_le (Nat.lt_succ_self a) (Nat.le_mul_of_pos_right _ hd)
    have hd' : x^n * x^d = x^n := by
      rw [← Nat.sub_add_cancel hn.le, pow_add, mul_assoc,← pow_add,
        show a+d = b by unfold d;omega,h]
    have hs (k : ℕ) : x^n * (x^d)^k = x^n := by
      induction k with
      | zero => simp
      | succ k ih => rw [pow_succ,← mul_assoc,ih,hd']
    refine ⟨n,by omega,?_⟩
    rw [sq]
    simpa only [← pow_mul,mul_comm d (a+1)] using hs (a+1)
  rcases lt_or_gt_of_ne hne with h|h
  · exact aux i j h he
  · exact aux j i h he.symm

set_option maxHeartbeats 1000000 in
lemma local_complete (B : Type*) [CommRing B] [IsDomain B] (I : Ideal B)
    [Finite (B ⧸ I)] [IsAdicComplete I B] : IsLocalRing B := by
  apply IsLocalRing.of_isUnit_or_isUnit_one_sub_self
  intro x
  let r := Ideal.Quotient.mk I
  obtain ⟨n,hn,h⟩ := idemp_pow (r x)
  let y := x^n
  have hy : (r y)^2 = r y := by simpa [y] using h
  let f : B[X] := X^2 - X
  have hm : f.Monic := monic_X_pow_sub (by rw [degree_X]; norm_num)
  have h0 : f.eval y ∈ I := by
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    simpa [f,r,sub_eq_zero] using hy
  have hu : IsUnit (r (f.derivative.eval y)) := by
    have hd : r (f.derivative.eval y) = 2 * r y - 1 := by simp [f,two_mul,add_mul]
    rw [hd]
    apply IsUnit.of_pow_eq_one (n := 2) _ (by decide)
    linear_combination 4 * hy
  obtain ⟨z,hz,hzy⟩ := HenselianRing.is_henselian (I := I) f hm y h0 hu
  have hzz : z * (z - 1) = 0 := by simpa [IsRoot,f,sq,mul_sub] using hz
  rcases mul_eq_zero.mp hzz with hz0|hz1
  · right
    apply isUnit_of_dvd_unit (one_sub_dvd_one_sub_pow x n)
    apply Ideal.isUnit_of_sub_one_mem_jacobson_bot
    apply IsAdicComplete.le_jacobson_bot I
    simpa [hz0,y] using hzy
  · left
    have hz1' := sub_eq_zero.mp hz1
    apply isUnit_of_dvd_unit (dvd_pow_self x hn.ne')
    apply Ideal.isUnit_of_sub_one_mem_jacobson_bot
    apply IsAdicComplete.le_jacobson_bot I
    simpa [hz1',y] using I.neg_mem hzy

set_option maxHeartbeats 1000000 in
lemma local_finite (A B : Type*) [CommRing A] [IsLocalRing A] [StrongRankCondition A]
    [CommRing B] [IsDomain B] [Algebra A B] [Module.Finite A B] [Module.Free A B]
    [Finite (ResidueField A)] [IsAdicComplete (maximalIdeal A) A] : IsLocalRing B := by
  let I := maximalIdeal A
  haveI : Finite (A ⧸ I) := inferInstanceAs (Finite (ResidueField A))
  haveI := complete_map A B I
  let e := (Algebra.TensorProduct.quotIdealMapEquivTensorQuot B I).toEquiv.trans
    (TensorProduct.comm A B (A ⧸ I)).toEquiv
  haveI : Finite (B ⧸ I.map (algebraMap A B)) := by
    haveI : Finite (TensorProduct A (A ⧸ I) B) := Module.finite_of_finite (A ⧸ I)
    exact Finite.of_equiv _ e.symm
  exact local_complete B (I.map (algebraMap A B))
end NFLift
