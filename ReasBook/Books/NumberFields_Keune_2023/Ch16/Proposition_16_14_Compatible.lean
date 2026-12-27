/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch16.Proposition_16_14_CompleteSymbol

@[expose] public noncomputable section
universe u v w
open scoped nonZeroDivisors WithZero
open IntermediateField Topology Filter Module IsLocalRing
namespace LocalField.NFNormOrder
set_option backward.isDefEq.respectTransparency false
local notation "v₀" => ValuativeRel.valuation
open scoped NumberField IsMulCommutative
open NumberField IsDedekindDomain NFGlobalize
variable {F : Type u} {E : Type v} [NormedField F] [Field E] [CharZero F] [CharZero E]
    [Algebra F E] {l : ℕ} [Fact l.Prime] [NormedAlgebra ℚ_[l] F]
    [FiniteDimensional ℚ_[l] F] [Algebra ℚ_[l] E] [IsScalarTower ℚ_[l] F E]
variable {K L : Type v} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    [IsAbelianGalois K L]

open Modulus
set_option maxHeartbeats 2000000 in
/-- Compare all intermediate norm subgroups using a single Artin
symbol of the top number field. The pullback of each fixing subgroup
is the norm group for that local intermediate field. -/
lemma compatible [FiniteDimensional F E] [IsAbelianGalois F E]
    (f : K →ₐ[ℚ] F) (j : L →ₐ[ℚ] E) (e : Gal(E/F) ≃* Gal(L/K))
    (hf : ∀ x : K, algebraMap F E (f x) = j (algebraMap K L x))
    (he : ∀ (σ : Gal(E/F)) (x : L), σ (j x) = j (e σ x))
    (a : F) (ha : a ∈ f.fieldRange) (hat : ℚ_[l]⟮a⟯ = ⊤)
    (b : E) (hb : b ∈ j.fieldRange) (hbt : ℚ_[l]⟮b⟯ = ⊤)
    (c : (J : IntermediateField F E) → J)
    (hc : ∀ J : IntermediateField F E, J.val (c J) ∈ j.fieldRange)
    (hct : ∀ J, ℚ_[l]⟮c J⟯ = ⊤) :
    ∃ ρ : Fˣ →* Gal(E/F), Function.Surjective ρ ∧
      (∀ x, ρ x = 1 ↔ x ∈ Algebra.normGroup F E) ∧
      ∀ (J : IntermediateField F E) (x : Fˣ), ρ x ∈ J.fixingSubgroup ↔
        x ∈ Algebra.normGroup F J := by
  letI : IsUltrametricDist F := IsUltrametricDist.of_normedAlgebra ℚ_[l]
  letI : CompleteSpace F := FiniteDimensional.complete ℚ_[l] F
  obtain ⟨p,i,hi,hf',hp⟩ := complete_at f hat ha
  obtain ⟨θ,hθ⟩ := NFIndex.exists_symbol L p
  obtain ⟨hr,hn⟩ := complete_symbol f j hf b hb hbt p i hi hf' hp θ hθ
  have hs := surjective_symbol e p θ hr
  let u := Units.mapEquiv i.toMulEquiv
  let ρ := e.symm.toMonoidHom.comp (θ.comp u.symm.toMonoidHom)
  refine ⟨ρ,e.symm.surjective.comp (hs.comp u.symm.surjective),?_,?_⟩
  · intro x
    change e.symm (θ (u.symm x)) = 1 ↔ _
    rw [map_eq_one_iff _ e.symm.injective,hn]
    rw [show Units.mapEquiv i.toMulEquiv (u.symm x) = x from u.apply_symm_apply x]
  · intro J x
    obtain ⟨B,g,hb',hg,hg'⟩ := submodel f j e hf he J (c J) (hc J)
    obtain ⟨θB,hθB⟩ := NFIndex.exists_symbol B p
    have hres := finiteArtinAt_restrict B p θ θB hθ hθB
    have hn' := (complete_symbol f g hg _ hb' (hct J) p i hi hf' hp θB hθB).2
    change e.symm (θ (u.symm x)) ∈ J.fixingSubgroup ↔ _
    rw [← hg',← MonoidHom.comp_apply,hres,hn']
    rw [show Units.mapEquiv i.toMulEquiv (u.symm x) = x from u.apply_symm_apply x]

end LocalField.NFNormOrder
