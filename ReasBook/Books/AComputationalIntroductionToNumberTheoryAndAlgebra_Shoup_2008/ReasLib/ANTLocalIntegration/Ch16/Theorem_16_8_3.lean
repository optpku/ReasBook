/-
Authors: Yankun Wang
-/

module
public import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.Ring

@[expose] public section
open Polynomial
namespace ANTLocal.Ch16
open scoped BigOperators

theorem polynomial_chinese_remainder
    {F : Type*} [Field F] {k : ℕ} (f g : Fin k → F[X])
    (hnz : ∀ i, f i ≠ 0) (hcop : Pairwise fun i j ↦ IsCoprime (f i) (f j)) :
    ∃ z : F[X], (∀ i, f i ∣ z - g i) ∧
      ∀ z' : F[X], (∀ i, f i ∣ z' - g i) ↔ (∏ i, f i) ∣ z' - z := by
  classical
  let other i := ∏ j ∈ Finset.univ.erase i, f j
  have hcoeff (i : Fin k) : ∃ u v : F[X], u * other i + v * f i = 1 :=
    IsCoprime.prod_left fun j hj => hcop (Finset.mem_erase.mp hj).1
  choose u v huv using hcoeff
  let term i := g i * (u i * other i)
  let z := ∑ i, term i
  have hz (i : Fin k) : f i ∣ z - g i := by
    have hrest : f i ∣ ∑ j ∈ Finset.univ.erase i, term j := by
      refine Finset.dvd_sum fun j hj => ?_
      have hi : i ∈ Finset.univ.erase j :=
        Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hj).1.symm, Finset.mem_univ i⟩
      exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem f hi) _) _
    have hterm : f i ∣ term i - g i := by
      refine ⟨-(g i * v i), ?_⟩
      calc
        term i - g i = g i * (u i * other i + v i * f i - 1) + f i * (-(g i * v i)) := by
          dsimp [term]
          ring
        _ = f i * (-(g i * v i)) := by rw [huv i, sub_self, mul_zero, zero_add]
    have hsum : (∑ j ∈ Finset.univ.erase i, term j) + term i = z :=
      Finset.sum_erase_add _ _ (Finset.mem_univ i)
    rw [← hsum, add_sub_assoc]
    exact dvd_add hrest hterm
  refine ⟨z, hz, fun z' => ⟨?_, ?_⟩⟩
  · intro hz'
    apply Fintype.prod_dvd_of_coprime hcop
    intro i
    simpa only [sub_sub_sub_cancel_right] using dvd_sub (hz' i) (hz i)
  · intro h i
    have hi : f i ∣ z' - z := (Finset.dvd_prod_of_mem f (Finset.mem_univ i)).trans h
    simpa only [sub_add_sub_cancel] using dvd_add hi (hz i)

end ANTLocal.Ch16
