/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Exercise_8_7_4_Polynomial
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.Combinatorics.HashFamily
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.OfFn
import Mathlib.Algebra.Polynomial.Roots
import all AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.Combinatorics.HashFamily

/-!
# Exercise 8.7.4 (book Exercise 8.50)

Let `p` be a prime and `ℓ` a positive integer. Let `S = Zₚ^{×(ℓ+1)}`, spelled
`Fin (ℓ + 1) → ZMod p`, and for each `r ∈ Zₚ` let `Φ_r : S → Zₚ` be the hash function
`(s_0, …, s_ℓ) ↦ s_0 + s_1 r + ⋯ + s_ℓ r^ℓ`, the polynomial evaluation map
`HashFamily.evalHash p ℓ r`.

The claim is that the family `{Φ_r}_{r ∈ Zₚ}` is an `ℓ/p`-almost universal family of hash
functions from `S` to `Zₚ`, i.e. `HashFamily.IsAlmostUniversal (evalHash p ℓ) ((ℓ : ℚ) / p)`.
-/

public section

namespace HashFamily

/-- Exercise 8.7.4 (book number Exercise 8.50): let `p` be a prime and `ℓ` a positive integer, and
let `S = Zₚ^{×(ℓ+1)}` (spelled `Fin (ℓ + 1) → ZMod p`). Then the family of hash functions
`Φ_r(s) = s_0 + s_1 r + ⋯ + s_ℓ r^ℓ` from `S` to `Zₚ`, indexed by `r ∈ Zₚ`, is an `ℓ/p`-almost
universal family of hash functions. -/
theorem evalHash_isAlmostUniversal (p ℓ : ℕ) [NeZero p] (hp : p.Prime) (hℓ : 0 < ℓ) :
    IsAlmostUniversal (evalHash p ℓ) ((ℓ : ℚ) / p) := by
  classical
  letI : Fact p.Prime := ⟨hp⟩
  intro s s' hne
  let f := Polynomial.ofFn (ℓ+1) (s-s')
  have hf : f ≠ 0 := by
    intro h
    apply hne
    exact sub_eq_zero.mp ((Polynomial.injective_ofFn (ℓ+1)) (by simpa only [map_zero] using h))
  have deg : f.natDegree ≤ ℓ :=
    Nat.lt_succ_iff.mp (Polynomial.ofFn_natDegree_lt (Nat.succ_pos ℓ) _)
  have rootsContain : collisionFiber (evalHash p ℓ) s s' ⊆ f.roots.toFinset := by
    intro a ha
    have h :
        evalHash p ℓ a s = evalHash p ℓ a s' :=
      (Finset.mem_filter.mp ha).2
    apply Multiset.mem_toFinset.mpr
    apply (Polynomial.mem_roots hf).mpr
    change f.eval a = 0
    rw [show f = ∑ i : Fin (ℓ+1), Polynomial.monomial i (s i - s' i)
        from Polynomial.ofFn_eq_sum_monomial _]
    simp only [Polynomial.eval_finsetSum, Polynomial.eval_monomial, sub_mul, Finset.sum_sub_distrib]
    exact sub_eq_zero.mpr (by simpa only [evalHash_apply] using h)
  have cap : (collisionFiber (evalHash p ℓ) s s').card ≤ ℓ :=
    (Finset.card_le_card rootsContain).trans
      ((Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' f).trans deg))
  rw [ZMod.card, div_mul_cancel₀ _ (by exact_mod_cast hp.ne_zero : (p : ℚ) ≠ 0)]
  exact_mod_cast cap

end HashFamily
