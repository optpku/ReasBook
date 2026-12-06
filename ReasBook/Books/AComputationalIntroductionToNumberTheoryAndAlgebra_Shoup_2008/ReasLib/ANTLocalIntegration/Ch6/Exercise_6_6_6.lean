/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.GroupTheory.FiniteAbelian.Basic
public import Mathlib.Data.ZMod.Basic

/-! # Exercise 6.6.6: the subgroup killed by a prime

Shoup Exercise 6.51. In a cyclic factor `ZMod m`, the kernel of multiplication by the
prime `p` has order `p` when `p ∣ m`, and otherwise is trivial. Taking kernels in each
coordinate gives the indicated product of copies of `ZMod p`.
-/

public section

universe u

namespace Ch6

/-- The subgroup `G{p}` consists of the elements killed by `p` itself. -/
theorem exercise_6_6_6 {G : Type u} [AddCommGroup G] (t : ℕ) (m : Fin t → ℕ) (p : ℕ)
    (hp : p.Prime) (hm : ∀ i, m i ≠ 0) (hG : Nonempty (G ≃+ (∀ i : Fin t, ZMod (m i)))) :
    Nonempty (AddSubgroup.torsionBy G (p : ℤ) ≃+
      (Fin (Finset.univ.filter fun i ↦ p ∣ m i).card → ZMod p)) :=
  sorry

theorem exercise_6_6_6_count {G : Type u} [AddCommGroup G] [Finite G] (t : ℕ) (m : Fin t → ℕ)
    (p : ℕ) (hp : p.Prime) (hm : ∀ i, m i ≠ 0)
    (hG : Nonempty (G ≃+ (∀ i : Fin t, ZMod (m i)))) :
    Nat.card (AddSubgroup.torsionBy G (p : ℤ)) = p ^ (Finset.univ.filter fun i ↦ p ∣ m i).card :=
  sorry

end Ch6
end
