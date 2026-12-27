/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch20.Notation_20_27_IdeleNorm
public import NumberFields_Keune_2023.Ch20.Lemma_20_17_SIdele
public import NumberFields_Keune_2023.Ch12.Proposition_12_37_Divisor

open scoped nonZeroDivisors
open IsDedekindDomain
open IsDedekindDomain.HeightOneSpectrum

noncomputable section

@[expose] public section

universe u

namespace NumberField

instance ringOfIntegersModuleFiniteInt (K : Type u) [Field K] [NumberField K] :
    Module.Finite ℤ (𝓞 K) :=
  inferInstance

/-- The `𝔭`-adic valuation `v_𝔭(α_𝔭) ∈ ℤᵐ⁰` of the `𝔭`-component of an idèle
`α ∈ 𝕁(K)`, read from the finite adèle component `(α : AdeleRing (𝓞 K) K).2 𝔭`. -/
public noncomputable def ideleComponentValuation (K : Type u) [Field K] [NumberField K]
    (α : IdeleGroup K) (𝔭 : HeightOneSpectrum (𝓞 K)) : WithZero (Multiplicative ℤ) :=
  Valued.v ((α : AdeleRing (𝓞 K) K).2 𝔭)

/-- The canonical ring homomorphism `K →+* FiniteAdeleRing (𝓞 K) K` from the number field to its
finite adèle ring; it is injective, which makes the finite adèle ring nontrivial. -/
public noncomputable def fieldToFiniteAdele (K : Type u) [Field K] [NumberField K] :
    K →+* FiniteAdeleRing (𝓞 K) K :=
  FiniteAdeleRing.algebraMap (R := 𝓞 K) (K := K)

/-- The canonical map `K →+* FiniteAdeleRing (𝓞 K) K` is injective. -/
public theorem fieldToFiniteAdele_injective (K : Type u) [Field K] [NumberField K] :
    Function.Injective (fieldToFiniteAdele K) := by
  obtain ⟨I,hI⟩ := Ideal.exists_maximal (𝓞 K)
  let v : HeightOneSpectrum (𝓞 K) := ⟨I,hI.isPrime,
    Ring.ne_bot_of_isMaximal_of_not_isField hI (RingOfIntegers.not_isField K)⟩
  intro a b hab
  exact (FinitePlace.embedding v).injective
    (congrArg (fun z : FiniteAdeleRing (𝓞 K) K => z v) hab)

/-- The finite adèle ring of a number field is nontrivial, since it receives an injective ring
homomorphism from the nontrivial field `K`. This is needed to know that the `𝔭`-component `α_𝔭` of
an idèle is a nonzero element of `K_𝔭`. -/
instance finiteAdeleRingNontrivial (K : Type u) [Field K] [NumberField K] :
    Nontrivial (FiniteAdeleRing (𝓞 K) K) :=
  Function.Injective.nontrivial (fieldToFiniteAdele_injective K)

/-- The adèle ring `AdeleRing (𝓞 K) K = InfiniteAdeleRing K × FiniteAdeleRing (𝓞 K) K` of a
number field is nontrivial; this lets `Units.ne_zero` apply to an idèle. -/
instance adeleRingNontrivial (K : Type u) [Field K] [NumberField K] :
    Nontrivial (AdeleRing (𝓞 K) K) :=
  Function.Injective.nontrivial (AdeleRing.algebraMap_injective (𝓞 K) K)

/-- The `𝔭`-component `α_𝔭` of an idèle `α ∈ 𝕁(K)` is nonzero: it is the finite component of a
unit of the adèle ring. Consequently its `𝔭`-adic valuation `v_𝔭(α_𝔭)` lies in the units `ℤᵐ⁰`. -/
public theorem ideleComponentValuation_ne_zero (K : Type u) [Field K] [NumberField K]
    (α : IdeleGroup K) (𝔭 : HeightOneSpectrum (𝓞 K)) :
    ideleComponentValuation K α 𝔭 ≠ 0 := by
  rw [ideleComponentValuation, Valuation.ne_zero_iff]
  exact IdeleBounds.fin_ne K α 𝔭

/-- The unit `α_𝔭 ∈ (K_𝔭)ˣ` underlying the `𝔭`-component of an idèle `α ∈ 𝕁(K)`: the
`𝔭`-adic valuation `v_𝔭(α_𝔭)` viewed as a unit of `WithZero (Multiplicative ℤ)`, using that
`α_𝔭` is nonzero. -/
public noncomputable def ideleComponentUnit (K : Type u) [Field K] [NumberField K]
    (α : IdeleGroup K) (𝔭 : HeightOneSpectrum (𝓞 K)) : (WithZero (Multiplicative ℤ))ˣ :=
  Units.mk0 (ideleComponentValuation K α 𝔭) (ideleComponentValuation_ne_zero K α 𝔭)

/-- The underlying element of `ideleComponentUnit K α 𝔭` is the valuation
`ideleComponentValuation K α 𝔭`. -/
public theorem ideleComponentUnit_val (K : Type u) [Field K] [NumberField K]
    (α : IdeleGroup K) (𝔭 : HeightOneSpectrum (𝓞 K)) :
    (ideleComponentUnit K α 𝔭 : WithZero (Multiplicative ℤ)) =
      ideleComponentValuation K α 𝔭 := by
  rw [ideleComponentUnit, Units.val_mk0]

public noncomputable def ideleExponent (K : Type u) [Field K] [NumberField K]
    (α : IdeleGroup K) (𝔭 : HeightOneSpectrum (𝓞 K)) : ℤ :=
  -WithZero.log (ideleComponentUnit K α 𝔭 : WithZero (Multiplicative ℤ))

/-- The exponential normalization of the idèle exponent recovers the `𝔭`-adic valuation of the
finite component: `WithZero.exp (-ideleExponent K α 𝔭) = ideleComponentValuation K α 𝔭`. -/
public theorem ideleExponent_exp (K : Type u) [Field K] [NumberField K]
    (α : IdeleGroup K) (𝔭 : HeightOneSpectrum (𝓞 K)) :
    WithZero.exp (-ideleExponent K α 𝔭) = ideleComponentValuation K α 𝔭 := by
  rw [ideleExponent, neg_neg, WithZero.exp_log (Units.ne_zero _)]
  exact ideleComponentUnit_val K α 𝔭

/-- With the multiplicative convention the additive order is minus the logarithm. -/
public theorem ideleExponent_add_valuation (K : Type u) [Field K] [NumberField K]
    (α : IdeleGroup K) (𝔭 : HeightOneSpectrum (𝓞 K)) :
    ideleExponent K α 𝔭 = -WithZero.log (ideleComponentValuation K α 𝔭) :=
  rfl

/-- The `𝔭`-adic exponent vanishes exactly when the `𝔭`-adic valuation of the finite component is
`1`, i.e. exactly when the idèle is a unit of `𝒪_𝔭` at `𝔭`. -/
public theorem ideleExponent_eq_zero_iff (K : Type u) [Field K] [NumberField K]
    (α : IdeleGroup K) (𝔭 : HeightOneSpectrum (𝓞 K)) :
    ideleExponent K α 𝔭 = 0 ↔ ideleComponentValuation K α 𝔭 = 1 := by
  rw [ideleExponent, neg_eq_zero, ← WithZero.exp_eq_one]
  have h : (ideleComponentUnit K α 𝔭 : WithZero (Multiplicative ℤ)) =
      ideleComponentValuation K α 𝔭 := ideleComponentUnit_val K α 𝔭
  rw [h, WithZero.exp_log (ideleComponentValuation_ne_zero K α 𝔭)]

/-- Every idèle `α ∈ 𝕁(K)` is a unit at all but finitely many finite primes, so only finitely many
`𝔭` divide the ideal `(α)`: the support of the exponent family `ideleExponent K α` is finite. -/
public theorem ideleExponent_support_finite (K : Type u) [Field K] [NumberField K]
    (α : IdeleGroup K) :
    (Function.support (ideleExponent K α)).Finite :=
  by
    apply (IdeleBounds.finite_support K α).subset
    intro p hp he
    apply hp
    rw [ideleExponent_eq_zero_iff]
    change Valued.v ((α : AdeleRing (𝓞 K) K).2 p) = 1
    apply le_antisymm
    · exact (Valued.toNormedField.norm_le_one_iff (x:=(α : AdeleRing (𝓞 K) K).2 p)).mp he.le
    · exact (Valued.toNormedField.one_le_norm_iff (x:=(α : AdeleRing (𝓞 K) K).2 p)).mp he.ge

public noncomputable def ideleDivisor (K : Type u) [Field K] [NumberField K]
    (α : IdeleGroup K) :
    HeightOneSpectrum (𝓞 K) →₀ ℤ :=
  Finsupp.ofSupportFinite (ideleExponent K α) (ideleExponent_support_finite K α)

/-- The divisor attached to an idèle `α ∈ 𝕁(K)`, evaluated at a finite prime `𝔭`, is the exponent
`v_𝔭(α_𝔭)`, i.e. `WithZero.log` of the unit `α_𝔭 ∈ K_𝔭ˣ`. -/
public theorem ideleDivisor_apply (K : Type u) [Field K] [NumberField K]
    (α : IdeleGroup K) (𝔭 : HeightOneSpectrum (𝓞 K)) :
    ideleDivisor K α 𝔭 = ideleExponent K α 𝔭 :=
  rfl

public theorem ideleExponent_eq_neg_add_valuation (K : Type u) [Field K] [NumberField K]
    (α : IdeleGroup K) (𝔭 : HeightOneSpectrum (𝓞 K)) :
    ideleExponent K α 𝔭 = -WithZero.log (ideleComponentValuation K α 𝔭) :=
  ideleExponent_add_valuation K α 𝔭

/-- Orientation bridge between the divisor attached to an idèle and the exponents of its fractional
ideal: at a finite prime `𝔭`, the exponent of `𝔭` in `(α)` is
`-(WithZero.log (v_𝔭(α_𝔭)))`, the additive `𝔭`-adic valuation of the finite component `α_𝔭`. -/
public theorem ideleDivisor_apply_eq_neg_add_valuation (K : Type u) [Field K] [NumberField K]
    (α : IdeleGroup K) (𝔭 : HeightOneSpectrum (𝓞 K)) :
    ideleDivisor K α 𝔭 = -WithZero.log (ideleComponentValuation K α 𝔭) :=
  ideleExponent_eq_neg_add_valuation K α 𝔭

/-- The idèle exponent vanishes on the subgroup `𝕁^{S_∞}(K) = 𝕁^∅(K)` of idèles whose finite
components are units of `𝒪_𝔭` at every finite prime. -/
public theorem ideleExponent_eq_zero_of_mem_SIdeleSubgroup (K : Type u) [Field K] [NumberField K]
    {α : IdeleGroup K}
    (hα : α ∈ SIdeleSubgroup K (∅ : Set (HeightOneSpectrum (𝓞 K))))
    (𝔭 : HeightOneSpectrum (𝓞 K)) :
    ideleExponent K α 𝔭 = 0 :=
  by
    obtain ⟨h,h'⟩ := (mem_SIdeleSubgroup_empty_iff K).mp hα 𝔭
    rw [ideleExponent_eq_zero_iff]
    apply le_antisymm h
    have hx := (IdeleBounds.fin_le K 𝔭 _).mpr h'
    rw [IdeleBounds.fin_inv,norm_inv] at hx
    exact (Valued.toNormedField.one_le_norm_iff
      (x:=(α : AdeleRing (𝓞 K) K).2 𝔭)).mp
      ((inv_le_one₀ (norm_pos_iff.mpr (IdeleBounds.fin_ne K α 𝔭))).mp hx)

/-- The divisor attached to an idèle is a group homomorphism `𝕁(K) → ⨁_𝔭 ℤ`, addition of
divisors being addition of exponents. -/
public noncomputable def ideleToDivisor (K : Type u) [Field K] [NumberField K] :
    IdeleGroup K →* Multiplicative (HeightOneSpectrum (𝓞 K) →₀ ℤ) where
  toFun α := Multiplicative.ofAdd (ideleDivisor K α)
  map_one' := by
    apply Multiplicative.ext
    ext 𝔭
    simp only [ideleDivisor]
    change ideleExponent K 1 𝔭 = 0
    simp only [ideleExponent]
    rw [ideleComponentUnit_val]
    rw [show ideleComponentValuation K 1 𝔭 = 1 from by
      simp only [ideleComponentValuation]
      rw [show (((1 : IdeleGroup K) : AdeleRing (𝓞 K) K).2 𝔭) = (1 : adicCompletion K 𝔭) from rfl]
      simp]
    simp
  map_mul' := by
    intro α β
    apply Multiplicative.ext
    ext 𝔭
    simp only [ideleDivisor]
    change ideleExponent K (α*β) 𝔭 = ideleExponent K α 𝔭 + ideleExponent K β 𝔭
    have he : ideleComponentValuation K (α*β) 𝔭 =
        ideleComponentValuation K α 𝔭 * ideleComponentValuation K β 𝔭 := by
      rw [ideleComponentValuation,IdeleBounds.fin_mul,map_mul]
      rfl
    rw [ideleExponent_add_valuation,he,WithZero.log_mul (ideleComponentValuation_ne_zero K α 𝔭)
      (ideleComponentValuation_ne_zero K β 𝔭),neg_add,ideleExponent_add_valuation,
      ideleExponent_add_valuation]

/-- The divisor map sends an idèle `α` to the finitely supported exponent family
`𝔭 ↦ ideleExponent K α 𝔭`, bundled multiplicatively as `⨁_𝔭 ℤ`. -/
public theorem ideleToDivisor_apply (K : Type u) [Field K] [NumberField K]
    (α : IdeleGroup K) :
    ideleToDivisor K α = Multiplicative.ofAdd (ideleDivisor K α) :=
  rfl

end NumberField
