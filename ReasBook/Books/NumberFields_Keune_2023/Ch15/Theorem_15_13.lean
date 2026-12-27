/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch15.Theorem_15_13_Descent
public import NumberFields_Keune_2023.Ch15.Theorem_15_13_ClassField
public import NumberFields_Keune_2023.Ch14.Definition_14_61

/-! # Theorem 15.7 · Keune, *Number Fields* -/

@[expose] public section

noncomputable section

universe u

namespace NumberField

theorem HasClassField.of_map_conorm {K K' : Type u} [Field K] [NumberField K] [Field K']
    [NumberField K'] [Algebra K K'] [FiniteDimensional K K'] [IsAbelianGalois K K']
    {HK HK' : Type u} [CommGroup HK] [CommGroup HK'] {ι : Type u} [Preorder ι]
    [IsDirectedOrder ι] (S : ConormSystem K K' HK HK' ι) (X : Subgroup HK) (hX : Finite X)
    (r : HK ≃* Modulus.globalRayCharacters K) (s : HK' ≃* Modulus.globalRayCharacters K')
    (hs : ∀ x, s (S.conorm x) = conorm K K' (r x))
    (h : HasClassFieldFor K' ((X.map S.conorm).map s.toMonoidHom)) : HasClassField K HK X := by
  apply NFDescent.abstract_of_actual r
  apply NFDescent.descend K K' _ (NFDescent.finite_map _ X hX)
  rw [Subgroup.map_map,← show s.toMonoidHom.comp S.conorm = (conorm K K').comp r.toMonoidHom
    from MonoidHom.ext hs,← Subgroup.map_map]
  exact h

/-- The conorm of the actual extension `K' / K` transfers class-field
existence back to the original finite subgroup. -/
theorem HasClassFieldFor.of_map_conorm
    {K K' : Type u} [Field K] [NumberField K] [Field K'] [NumberField K']
    [Algebra K K'] [FiniteDimensional K K'] [IsAbelianGalois K K']
    (X : Subgroup (Modulus.globalRayCharacters K)) (hX : Finite X)
    (h : HasClassFieldFor K' (X.map (conorm K K'))) : HasClassFieldFor K X :=
  NFDescent.descend K K' X hX h

end NumberField
