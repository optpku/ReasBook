/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch21.AKSMachine.CyclicAlgebra

@[expose] public section

namespace AKS.IntProgram.Cyclic

open Polynomial

theorem interpret_constant {n r : ℕ} (rPos : 0 < r) (j : ℕ) :
    interpret (n:=n) (fun i : Fin r => if i.val=0 then j else 0) =
      quotient n r (C (j : ZMod n)) := by
  have h : (canonicalPolynomial (n:=n) fun i : Fin r => if i.val=0 then j else 0) = C (j : ZMod n) := by
    unfold canonicalPolynomial
    rw [Finset.sum_eq_single (⟨0,rPos⟩ : Fin r)]
    · simp
    · intro i _ hi
      simp [show i.val≠0 from fun h => hi (Fin.ext h)]
    · simp
  rw [interpret,h]

theorem interpret_unit {n r : ℕ} (rPos : 0 < r) :
    interpret (n:=n) (fun i : Fin r => if i.val=0 then 1 else 0) = 1 := by
  rw [interpret_constant rPos]
  simp

theorem polynomial_pair_coeff {n r : ℕ} (rPos : 0 < r) (nLarge : 1 < n)
    (e j : ℕ) (eNonzero : e % r ≠ 0) (jSmall : j < n) :
    polynomialPair n rPos e j = fun i => if i.val=e % r then 1 else if i.val=0 then j else 0 := by
  funext i
  have z : (shift rPos 0 : Fin r).val = 0 := by simp [shift]
  have eVal : (shift rPos e : Fin r).val = e % r := rfl
  have eq0 : i = shift rPos 0 ↔ i.val=0 := Fin.ext_iff.trans (by rw [z])
  have eqe : i = shift rPos e ↔ i.val=e % r := Fin.ext_iff.trans (by rw [eVal])
  by_cases hi : i.val=e % r
  · have near : i.val≠0 := fun h => eNonzero (hi.symm.trans h)
    simp [polynomialPair,addAt,eqe,eq0,hi,eNonzero,Nat.mod_eq_of_lt nLarge]
  · by_cases hz : i.val=0
    · simp [polynomialPair,addAt,eqe,eq0,hz,Ne.symm eNonzero,Nat.mod_eq_of_lt jSmall]
    · simp [polynomialPair,addAt,eqe,eq0,hi,hz]

theorem interpret_sparse_pair {n r : ℕ} (rPos : 0 < r) (nLarge : 1 < n)
    (e j : ℕ) (eNonzero : e % r ≠ 0) (jSmall : j < n) :
    interpret (n:=n) (fun i : Fin r => if i.val=e % r then 1 else if i.val=0 then j else 0) =
      quotient n r (X^e+C (j : ZMod n)) := by
  rw [←polynomial_pair_coeff rPos nLarge e j eNonzero jSmall]
  exact interpret_polynomialPair rPos e j

theorem interpret_sparse_pair_zero_first {n r : ℕ} (rPos : 0 < r) (nLarge : 1 < n)
    (e j : ℕ) (eNonzero : e % r ≠ 0) (jSmall : j < n) :
    interpret (n:=n) (fun i : Fin r => if i.val=0 then j else if i.val=e % r then 1 else 0) =
      quotient n r (X^e+C (j : ZMod n)) := by
  have h : (fun i : Fin r => if i.val=0 then j else if i.val=e % r then 1 else 0) =
      fun i : Fin r => if i.val=e % r then 1 else if i.val=0 then j else 0 := by
    funext i
    by_cases zero : i.val=0
    · simp [zero,Ne.symm eNonzero]
    · simp [zero]
  rw [h]
  exact interpret_sparse_pair rPos nLarge e j eNonzero jSmall

end AKS.IntProgram.Cyclic
