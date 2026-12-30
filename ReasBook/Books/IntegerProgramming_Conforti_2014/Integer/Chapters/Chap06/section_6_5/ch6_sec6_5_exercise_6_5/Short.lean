/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import Mathlib

/-! Exercise 6.5: the determinant bounds the length of a componentwise
minimal nonnegative integer solution in a fixed residue class. -/
namespace Exercise65
open scoped Matrix
variable {B N : Type} [Fintype B] [DecidableEq B] [Fintype N]

theorem index_eq (A : Matrix B B ℤ) (hd : A.det ≠ 0) :
    Nat.card ((B → ℤ) ⧸ (Matrix.toLin' A).range) = A.det.natAbs := by
  have inj : Function.Injective (Matrix.toLin' A) := by
    intro x y e
    simp only [Matrix.toLin'_apply] at e
    have h := congrArg A.adjugate.mulVec e
    rw [Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,Matrix.adjugate_mul,
      Matrix.smul_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec,Matrix.one_mulVec] at h
    ext i
    exact mul_left_cancel₀ hd (congrFun h i)
  let f := Matrix.toLin' A
  let e := LinearEquiv.ofInjective f inj
  rw [← Submodule.natAbs_det_equiv f.range e]
  change (LinearMap.det (Matrix.toLin' A)).natAbs = _
  rw [LinearMap.det_toLin']

private lemma chain (y : N → ℤ) (hy : 0 ≤ y) (k : ℕ) (hk : (k:ℤ) ≤ ∑ j, y j) :
    ∃ u : ℕ → N → ℤ, Monotone u ∧ ∀ i ≤ k, 0 ≤ u i ∧ u i ≤ y ∧ ∑ j, u i j = (i:ℤ) := by
  classical
  induction k with
  | zero =>
    refine ⟨fun _ => 0,monotone_const,fun i hi => ?_⟩
    have : i = 0 := by omega
    simp [this,hy]
  | succ k ih =>
    obtain ⟨u,mono,h⟩ := ih (by omega)
    obtain ⟨p,l,e⟩ := h k le_rfl
    have lt : ∑ j, u k j < ∑ j, y j := by omega
    obtain ⟨j,_,hj⟩ := Finset.exists_lt_of_sum_lt lt
    let v := u k + Pi.single j (1:ℤ)
    have ge : u k ≤ v := by
      intro i
      by_cases h : i = j <;> simp [v,h]
    have le : v ≤ y := by
      intro i
      by_cases eq : i = j
      · subst i; simpa [v] using (show u k j + 1 ≤ y j by omega)
      simpa [v,eq] using l i
    refine ⟨fun i => if i ≤ k then u i else v,?_,?_⟩
    · intro i a ia
      dsimp only
      split_ifs with hi ha ha
      · exact mono ia
      · exact (mono hi).trans ge
      · omega
      exact le_rfl
    intro i hi
    by_cases hi' : i ≤ k
    · simpa [hi'] using h i hi'
    have e' : i = k+1 := by omega
    simp only [if_neg hi']
    refine ⟨p.trans ge,le,?_⟩
    simp [v,Finset.sum_add_distrib,e,e',Pi.single_apply]

/-- The original equations, with both blocks integer. Only nonbasic
variables retain their lower bounds. -/
def Feasible (A : Matrix B B ℤ) (C : Matrix B N ℤ) (b z : B → ℤ) (y : N → ℤ) : Prop :=
  0 ≤ y ∧ A *ᵥ z + C *ᵥ y = b

theorem length_bound (A : Matrix B B ℤ) (C : Matrix B N ℤ) (b z : B → ℤ) (y : N → ℤ)
    (hd : A.det ≠ 0) (hy : Feasible A C b z y)
    (minimal : ∀ w v, Feasible A C b w v → v ≤ y → ∑ j, y j ≤ ∑ j, v j) :
    ∑ j, y j ≤ (A.det.natAbs : ℤ) - 1 := by
  classical
  let L := (Matrix.toLin' A).range
  let k := (∑ j, y j).toNat
  have ek : (k:ℤ) = ∑ j, y j := Int.toNat_of_nonneg (Finset.sum_nonneg fun j _ => hy.1 j)
  obtain ⟨u,mono,h⟩ := chain y hy.1 k ek.le
  let f : Fin (k+1) → (B → ℤ) ⧸ L := fun i => Submodule.Quotient.mk (C *ᵥ u i)
  have order (i j : Fin (k+1)) (ij : i ≤ j) (e : f j = f i) : j ≤ i := by
    obtain ⟨w,hw⟩ := (Submodule.Quotient.eq L).mp e
    change A *ᵥ w = C *ᵥ u j - C *ᵥ u i at hw
    obtain ⟨pi,_,si⟩ := h i (by omega)
    obtain ⟨_,lj,sj⟩ := h j (by omega)
    let v := y - (u j - u i)
    have hv : Feasible A C b (z+w) v := by
      constructor
      · exact sub_nonneg.mpr ((sub_le_self _ pi).trans lj)
      unfold v
      rw [Matrix.mulVec_add,Matrix.mulVec_sub,Matrix.mulVec_sub,hw,← hy.2]
      abel
    have ineq := minimal _ _ hv (sub_le_self _ (sub_nonneg.mpr (mono ij)))
    simp only [v,Pi.sub_apply,Finset.sum_sub_distrib,si,sj] at ineq
    omega
  have inj : Function.Injective f := by
    intro i j e
    rcases le_total i j with l|l
    · exact le_antisymm l (order i j l e.symm)
    exact le_antisymm (order j i l e) l
  have card : Nat.card ((B → ℤ) ⧸ L) = A.det.natAbs := index_eq A hd
  letI : Finite ((B → ℤ) ⧸ L) := Nat.finite_of_card_ne_zero (by
    rw [card]; exact (Int.natAbs_pos.mpr hd).ne')
  have n := Nat.card_le_card_of_injective f inj
  rw [Nat.card_fin,card] at n
  omega

theorem shorten (A : Matrix B B ℤ) (C : Matrix B N ℤ) (b z : B → ℤ) (y : N → ℤ)
    (hd : A.det ≠ 0) (hy : Feasible A C b z y) :
    ∃ w v, Feasible A C b w v ∧ v ≤ y ∧ ∑ j, v j ≤ (A.det.natAbs : ℤ) - 1 := by
  classical
  let P := fun n : ℕ => ∃ w v, Feasible A C b w v ∧ v ≤ y ∧ (∑ j, v j).toNat = n
  have ex : ∃ n, P n := ⟨_,z,y,hy,le_rfl,rfl⟩
  obtain ⟨w,v,hv,vy,e⟩ := Nat.find_spec ex
  refine ⟨w,v,hv,vy,length_bound A C b w v hd hv ?_⟩
  intro a u hu uv
  have le : Nat.find ex ≤ (∑ j, u j).toNat :=
    Nat.find_min' ex ⟨a,u,hu,uv.trans vy,rfl⟩
  have pos : 0 ≤ ∑ j, u j := Finset.sum_nonneg fun j _ => hu.1 j
  omega
end Exercise65
