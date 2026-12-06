/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.Group.Subgroup.ZPowers.Lemmas

namespace Ch6

/-- The element `n * z` of the subgroup `nℤ = {n * w : w ∈ ℤ}`. -/
private def zmultipleOf (n z : ℤ) : AddSubgroup.zmultiples n :=
  ⟨n * z, by
    rw [mul_comm n z]
    exact AddSubgroup.intCast_mul_mem_zmultiples n z⟩

/-- The element `n * z` equals the element `n * (-z)` negated. -/
private lemma zmultipleOf_neg (n z : ℤ) : zmultipleOf n (-z) = -zmultipleOf n z := by
  apply Subtype.ext
  simp only [zmultipleOf, AddSubgroup.coe_neg, Subtype.coe_mk]
  exact mul_neg n z

/- Example 6.1.2: for each integer `n`, the set `nℤ = {n * z : z ∈ ℤ}` under addition forms an
abelian group, with `0` the identity and `n * (-z)` the inverse of `n * z`. -/
#check (AddSubgroup.zmultiples : ℤ → AddSubgroup ℤ)
#check (fun (n : ℤ) ↦ (inferInstance : AddCommGroup (AddSubgroup.zmultiples n)))
#check (fun (n z : ℤ) ↦ (zmultipleOf n z : AddSubgroup.zmultiples n))
#check (fun (n z : ℤ) ↦
  (add_zero (zmultipleOf n z) : zmultipleOf n z + 0 = zmultipleOf n z))
#check (fun (n z : ℤ) ↦
  (show zmultipleOf n z + zmultipleOf n (-z) = 0 by rw [zmultipleOf_neg, add_neg_cancel]))
#check (Int.mem_zmultiples_iff : ∀ {a b : ℤ}, b ∈ AddSubgroup.zmultiples a ↔ a ∣ b)

end Ch6
