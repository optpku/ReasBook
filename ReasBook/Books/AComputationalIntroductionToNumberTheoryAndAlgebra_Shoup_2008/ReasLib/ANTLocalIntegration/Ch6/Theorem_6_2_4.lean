/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch6.Theorem_6_2_3

/-!
# Theorem 6.2.4: the subgroups of `ZMod n` are the `dZ_n` for positive divisors `d` of `n`

Shoup, Theorem 6.10 (labelled Theorem 6.2.4 here), §6.2. For `n > 0`, every subgroup `G` of the
additive group `ZMod n` is `dZ_n` for a unique positive integer `d` dividing `n`, and for positive
divisors `d₁`, `d₂` of `n` one has `d₁Z_n ⊆ d₂Z_n` if and only if `d₂ ∣ d₁`.

Translation. The subset `dZ_n = {[d z] : z ∈ ℤ}` is mathlib's `AddSubgroup.zmultiples (d : ZMod n)`,
a bundled `AddSubgroup (ZMod n)`. Positivity of `d` cannot be dropped without also fixing the sign:
over `ℤ` the subgroups `dℤ` and `(-d)ℤ` coincide, so uniqueness needs a choice of sign (here a
positive divisor). The proof's integer lift `H = {z : [z] ∈ G}` is the preimage
`(Int.castAddHom (ZMod n)) ⁻¹ G`, and it is a subgroup of `ℤ` containing `nℤ`.
-/

public section

namespace Ch6

/-- Theorem 6.2.4 (1): every subgroup `G` of the additive group `ZMod n` (`n > 0`) is `dZ_n` for a
unique positive natural number `d` dividing `n`, i.e. `G = AddSubgroup.zmultiples (d : ZMod n)`. -/
theorem zmod_zmultiples_positive_divisor_unique (n : ℕ) (hn : 0 < n) (G : AddSubgroup (ZMod n)) :
    ∃! d : ℕ, 0 < d ∧ d ∣ n ∧ G = AddSubgroup.zmultiples (d : ZMod n) :=
  by
    let f := Int.castAddHom (ZMod n)
    have hsur : Function.Surjective f := ZMod.intCast_surjective
    obtain ⟨d, hd, _⟩ := eq_zmultiples_of_nonneg (G.comap f)
    have hk : f.ker = AddSubgroup.zmultiples (n : ℤ) := ZMod.ker_intCastAddHom n
    have hle : AddSubgroup.zmultiples (n : ℤ) ≤ AddSubgroup.zmultiples (d : ℤ) := by
      rw [← hk, ← hd]
      exact AddSubgroup.ker_le_comap f G
    have hdn := (zmultiples_subset_iff_nat n d).mp hle
    have hdp : 0 < d := Nat.pos_of_dvd_of_pos hdn hn
    have mapZ (x : ℕ) :
        (AddSubgroup.zmultiples (x : ℤ)).map f = AddSubgroup.zmultiples (x : ZMod n) := by
      rw [f.map_zmultiples]
      simp [f]
    have hmap : G = AddSubgroup.zmultiples (d : ZMod n) := by
      rw [← mapZ, ← hd]
      exact (AddSubgroup.map_comap_eq_self_of_surjective hsur G).symm
    refine ⟨d, ⟨hdp, hdn, hmap⟩, fun d' hd' ↦ ?_⟩
    have h' : f.ker ≤ AddSubgroup.zmultiples (d' : ℤ) := by
      rw [hk, zmultiples_subset_iff_nat]
      exact hd'.2.1
    have hd'' : G.comap f = AddSubgroup.zmultiples (d' : ℤ) := by
      rw [hd'.2.2, ← mapZ]
      exact AddSubgroup.comap_map_eq_self h'
    exact Nat.dvd_antisymm ((zmultiples_subset_iff_nat d d').mp (hd.symm.trans hd'').le)
      ((zmultiples_subset_iff_nat d' d).mp (hd''.symm.trans hd).le)

/-- Clause (2) of Theorem 6.2.4: for positive divisors `d₁`, `d₂` of `n`, the inclusion
`d₁Z_n ⊆ d₂Z_n` holds if and only if `d₂ ∣ d₁`. -/
theorem zmod_zmultiples_subset_iff (n d₁ d₂ : ℕ) (h₁ : 0 < d₁) (h₁n : d₁ ∣ n)
    (h₂ : 0 < d₂) (h₂n : d₂ ∣ n) :
    AddSubgroup.zmultiples (d₁ : ZMod n) ≤ AddSubgroup.zmultiples (d₂ : ZMod n) ↔ d₂ ∣ d₁ :=
  by
    let f := Int.castAddHom (ZMod n)
    have mapZ (x : ℕ) :
        (AddSubgroup.zmultiples (x : ℤ)).map f = AddSubgroup.zmultiples (x : ZMod n) := by
      rw [f.map_zmultiples]
      simp [f]
    rw [← mapZ, ← mapZ, AddSubgroup.map_le_iff_le_comap]
    have hker : f.ker ≤ AddSubgroup.zmultiples (d₂ : ℤ) := by
      rw [show f.ker = AddSubgroup.zmultiples (n : ℤ) from ZMod.ker_intCastAddHom n,
        zmultiples_subset_iff_nat]
      exact h₂n
    rw [AddSubgroup.comap_map_eq_self hker, zmultiples_subset_iff_nat]

end Ch6

end
