/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.EqualDegree.Moment
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.Theorem_20_5_4_OddSplitter
import Mathlib.Tactic
@[expose] public section
namespace ANTLocal.Ch20.CantorZassenhaus
open ANTLocal.Ch20.EqualDegreeOutput
open scoped BigOperators Classical ENNReal

/-- In the residue product, fixing all but one coordinate leaves exactly
the unconditioned fibre cardinality at the last coordinate. -/
theorem distinct_pair_sum {n : ℕ} (E : Fin n → Type*) [∀ i, Fintype (E i)]
    (bit : ∀ i, E i → Bool)
    (fibres : ∀ j b, 3*(∑ v : E j, if bit j v=b then 1 else 0) ≤ 2*Fintype.card (E j))
    (i j : Fin n) (ne : i≠j) :
    3*(∑ x : ∀ t,E t, if bit i (x i)=bit j (x j) then 1 else 0) ≤ 2*Fintype.card (∀ t,E t) := by
  classical
  let R := (∀ t : {t : Fin n // t≠j}, E t)
  let e := Equiv.piSplitAt j E
  let fn (w : E j × R) := if bit j w.1=bit i (w.2 ⟨i,ne⟩) then 1 else 0
  have eq : (∑ x : ∀ t,E t, if bit i (x i)=bit j (x j) then 1 else 0) = ∑ w,fn w :=
    Fintype.sum_equiv e _ _ (fun x ↦ by simp [e,fn,eq_comm])
  rw [eq, Fintype.sum_prod_type, Finset.sum_comm,Finset.mul_sum,Fintype.card_congr e,Fintype.card_prod]
  calc
    _ ≤ ∑ w : R, 2*Fintype.card (E j) := Finset.sum_le_sum fun w _ ↦ fibres j (bit i (w ⟨i,ne⟩))
    _ = _ := by simp [R]; ring

/-- Exact ordered-pair interpretation of the two child sizes squared. -/
theorem mask_pairs {n : ℕ} (b : Fin n → Bool) :
    trueCount b ^ 2 + falseCount b ^ 2 =
      ∑ i, ∑ j, if b i=b j then 1 else 0 := by
  classical
  have ct : trueCount b = ∑ i, if b i=true then 1 else 0 := by simp [trueCount,Finset.sum_ite]
  have cf : falseCount b = ∑ i, if b i=false then 1 else 0 := by simp [falseCount,Finset.sum_ite]
  rw [ct,cf,pow_two,pow_two,Finset.sum_mul,Finset.sum_mul,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum,Finset.mul_sum,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  cases h : b i <;> cases k : b j <;> simp [h,k]

theorem moment_integer {n : ℕ} (k : ℕ) (two : 2≤n)
    (E : Fin n → Type*) [∀ i, Fintype (E i)] (bit : ∀ i, E i → Bool)
    (fibres : ∀ j b, 3*(∑ v : E j, if bit j v=b then 1 else 0) ≤ 2*Fintype.card (E j)) :
    6*(∑ x : ∀ i, E i, maskDegreeWeight k (fun i ↦ bit i (x i)))
       ≤ 5*(k*n)^2*Fintype.card (∀ i,E i) := by
  classical
  let N:=Fintype.card (∀ i,E i)
  let ev (i j : Fin n) (x : ∀ i,E i) := if bit i (x i)=bit j (x j) then 1 else 0
  have split (i j : Fin n) : 3*(∑ x,ev i j x) ≤ 2*N+(if j=i then N else 0) := by
    by_cases same : j=i
    · subst j; simp [ev,N]; omega
    · simpa [same,ev,N] using distinct_pair_sum E bit fibres i j (Ne.symm same)
  have b (i : Fin n) : 3*(∑ j,∑ x,ev i j x) ≤ n*(2*N)+N := by
    rw [Finset.mul_sum]
    calc
      _ ≤ ∑ j, (2*N+(if j=i then N else 0)) := Finset.sum_le_sum (fun j _ ↦ split i j)
      _ = _ := by simp [Finset.sum_add_distrib]
  have bound : 3*(∑ i,∑ j,∑ x,ev i j x) ≤ n*(n*(2*N)+N) := by
    rw [Finset.mul_sum]
    simpa using (Finset.sum_le_sum (s:=Finset.univ) (fun i _ ↦ b i))
  have eq : (∑ x : ∀ i,E i,maskDegreeWeight k (fun i ↦ bit i (x i))) =
      k^2*(∑ i,∑ j,∑ x,ev i j x) := by
    rw [Finset.sum_comm (f:=fun i j ↦ ∑ x,ev i j x)]
    simp_rw [Finset.sum_comm (f:=fun i x ↦ ev i _ x)]
    rw [Finset.sum_comm (f:=fun j x ↦ ∑ i,ev i j x),Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    unfold maskDegreeWeight
    rw [Finset.sum_comm (f:=fun j i ↦ ev i j x),←mask_pairs (fun i ↦ bit i (x i))]
    ring
  rw [eq]
  have nb : 2*n ≤ n*n := Nat.mul_le_mul_right n two
  have term := Nat.mul_le_mul_right N nb
  change _ ≤ 5*(k*n)^2*N
  calc
    _ = (2*k^2)*(3*(∑ i,∑ j,∑ x,ev i j x)) := by ring
    _ ≤ (2*k^2)*(n*(n*(2*N)+N)) := Nat.mul_le_mul_left _ bound
    _ ≤ _ := by nlinarith [Nat.mul_le_mul_left (k^2) term]

end ANTLocal.Ch20.CantorZassenhaus
