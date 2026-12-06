/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.EqualDegree.SampleLaw
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.List.Nodup
public import Mathlib.Data.Nat.Size
public import Mathlib.FieldTheory.Finite.Basic

@[expose] public section

namespace ANTLocal.Ch20.EqualDegreeOutput

open Polynomial
open scoped BigOperators

/-- The bit width minus one equals the positive binary extension degree. -/
theorem characteristicTwo_width {F : Type*} [Field F] [Fintype F] (hc : ringChar F = 2) :
    let w := Nat.size (Fintype.card F) - 1
    0 < w ∧ Fintype.card F = 2^w := by
  letI : CharP F 2 := ringChar.of_eq hc
  obtain ⟨w, _, hw⟩ := FiniteField.card F 2
  dsimp only
  rw [hw, Nat.size_pow, Nat.add_sub_cancel]
  exact ⟨w.pos, rfl⟩

/-- A nonterminal live block has at least two distinct irreducible factors. -/
theorem equalDegree_nonleaf_family {F : Type*} [Field F] (g : F[X]) (k : ℕ)
    (hm : g.Monic) (hs : Squarefree g) (large : k < g.natDegree) (kpos : 0 < k)
    (each : ∀ p : F[X], Irreducible p → p ∣ g → p.natDegree = k) :
    ∃ (r : ℕ) (p : Fin r → F[X]), 2 ≤ r ∧ g = ∏ i,p i ∧
      (∀ i, (p i).Monic ∧ Irreducible (p i) ∧ (p i).natDegree = k) ∧ Function.Injective p := by
  obtain ⟨_, pairs, _, good,pairwise,prod,sz⟩ := encoded_equal_degree_factors g k hm hs each
  let l := pairs.map Prod.fst
  let p := l.get
  have nodup : l.Nodup := List.pairwise_map.mpr pairwise
  have two : 2 ≤ l.length := by
    by_contra not
    have le : l.length ≤ 1 := by omega
    have small := Nat.mul_le_mul_left k le
    rw [show l.length = pairs.length by simp [l],sz,mul_one] at small
    omega
  refine ⟨l.length,p,two,?_,?_,nodup.injective_get⟩
  · change g = ∏ i : Fin l.length,l[i.1]
    rw [Fin.prod_univ_getElem]
    exact prod.symm
  · intro i
    obtain ⟨e, em, en⟩ : ∃ e ∈ pairs, e.1 = p i :=
      List.mem_map.mp (List.get_mem l i)
    rw [← en]
    exact ⟨(good e em).1,(good e em).2.1,(good e em).2.2.1⟩

end ANTLocal.Ch20.EqualDegreeOutput
end
