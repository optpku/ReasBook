/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch15.Proposition_15_19_KummerPower

/-! # Proposition 15.11 · Keune, *Number Fields* -/

@[expose] public section

noncomputable section

universe u v

namespace NumberField

theorem kummer_pow_eq_sup_closure {K : Type u} {L : Type v} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] {n : ℕ} (hn : 0 < n) {r : ℕ} (α : Fin r → Lˣ) (a : Fin r → Kˣ)
    (hAdj : IntermediateField.adjoin K (Set.range (fun j ↦ (α j : L))) = ⊤)
    (hK : IsKummerExtension n K L)
    (hα : ∀ j, Units.map (algebraMap K L).toMonoidHom (a j) = α j ^ n) :
    kummerPowSubgroup L n = adjoinRoots n a := by
  letI := hK.isAbelianGalois
  exact kummer_generated_aux hn α a hAdj hK.primitiveRoots_nonempty
    (Monoid.exponent_dvd_iff_forall_pow_eq_one.mp hK.exponent_dvd) hα

theorem mem_kummer_pow_eq_sup_closure {K : Type u} {L : Type v} [Field K] [Field L]
    [Algebra K L] [FiniteDimensional K L] {n : ℕ} (hn : 0 < n) {r : ℕ} (α : Fin r → Lˣ)
    (a : Fin r → Kˣ)
    (hAdj : IntermediateField.adjoin K (Set.range (fun j ↦ (α j : L))) = ⊤)
    (hK : IsKummerExtension n K L)
    (hα : ∀ j, Units.map (algebraMap K L).toMonoidHom (a j) = α j ^ n) (x : Kˣ) :
    x ∈ kummerPowSubgroup L n ↔ x ∈ adjoinRoots n a := by
  rw [kummer_pow_eq_sup_closure hn α a hAdj hK hα]

end NumberField
