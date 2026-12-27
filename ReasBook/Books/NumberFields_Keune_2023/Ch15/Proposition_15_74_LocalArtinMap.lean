/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch12.Proposition_12_37_Divisor
public import Mathlib.RingTheory.DedekindDomain.AdicValuation
public import Mathlib.RingTheory.ClassGroup.Basic
public import Mathlib.FieldTheory.Galois.Abelian
public import Mathlib.RingTheory.Unramified.Locus

@[expose] public section

open scoped NumberField nonZeroDivisors WithZero
open IsDedekindDomain

noncomputable section

universe u

namespace IsDedekindDomain

namespace HeightOneSpectrum

section LocalData

variable {R : Type u} [CommRing R] [IsDedekindDomain R]
variable (K : Type u) [Field K] [Algebra R K] [IsFractionRing R K]

def adicValuation (v : HeightOneSpectrum R) (x : v.adicCompletion K) : ℤ :=
  -WithZero.log (Valued.v x)

/-- The valuation `v_𝔭` is the negative of the logarithm of the canonical valuation of the
`𝔭`-adic completion. -/
theorem adicValuation_apply (v : HeightOneSpectrum R) (x : v.adicCompletion K) :
    adicValuation K v x = -WithZero.log (Valued.v x) := rfl

/-- The valuation `v_𝔭` is additive on the units of the `𝔭`-adic completion. -/
theorem adicValuation_mul (v : HeightOneSpectrum R) (x y : (v.adicCompletion K)ˣ) :
    adicValuation K v ((x * y : (v.adicCompletion K)ˣ) : v.adicCompletion K) =
      adicValuation K v (x : v.adicCompletion K) +
        adicValuation K v (y : v.adicCompletion K) := by
  rw [adicValuation,adicValuation,adicValuation,Units.val_mul,map_mul,
    WithZero.log_mul ((Valuation.ne_zero_iff (Valued.v : Valuation (v.adicCompletion K) ℤᵐ⁰)).mpr (Units.ne_zero x)) ((Valuation.ne_zero_iff (Valued.v : Valuation (v.adicCompletion K) ℤᵐ⁰)).mpr (Units.ne_zero y)),neg_add]

/-- The valuation `v_𝔭` vanishes exactly on the units of the valuation ring of the `𝔭`-adic
completion, i.e. on the local units. -/
theorem adicValuation_eq_zero_iff (v : HeightOneSpectrum R) (x : (v.adicCompletion K)ˣ) :
    adicValuation K v (x : v.adicCompletion K) = 0 ↔
      x ∈ (v.adicCompletionIntegers K).units := by
  rw [adicCompletionIntegers.mem_units_iff_valued_eq_one,adicValuation,neg_eq_zero]
  constructor
  · intro h
    have hx : Valued.v (x:v.adicCompletion K) ≠ 0 := (Valuation.ne_zero_iff (Valued.v : Valuation (v.adicCompletion K) ℤᵐ⁰)).mpr (Units.ne_zero x)
    rw [← WithZero.exp_log hx,h,WithZero.exp_zero]
  · intro h; rw [h,WithZero.log_one]

/-- On the image of `K`, the valuation `v_𝔭` of the `𝔭`-adic completion is the negative of the
logarithm of the `𝔭`-adic valuation `v.valuation K` of the global field, i.e. it agrees with the
usual `𝔭`-adic valuation of `K`. -/
theorem adicValuation_coe (v : HeightOneSpectrum R) (x : Kˣ) :
    adicValuation K v (x : v.adicCompletion K) = -WithZero.log (v.valuation K (x : K)) := by
  rw [adicValuation, valuedAdicCompletion_eq_valuation']

/-- The valuation `v_𝔭` of the `𝔭`-adic completion takes the value `1` on the image of a
uniformizer of the prime `𝔭`. -/
theorem adicValuation_uniformizer (v : HeightOneSpectrum R) (π : v.intValuation.Uniformizer) :
    adicValuation K v ((algebraMap R K π.val : K) : v.adicCompletion K) = 1 := by
  rw [adicValuation, valuedAdicCompletion_eq_valuation', valuation_of_algebraMap, intValuation_uniformizer]
  simp

/-- The fractional ideal underlying `primeIdealUnit` is the prime ideal `v.asIdeal`. -/
theorem coe_primeIdealUnit (v : HeightOneSpectrum R) :
    (primeIdealUnit K v : FractionalIdeal R⁰ K) = (v.asIdeal : FractionalIdeal R⁰ K) :=
  rfl

def normalizedPrincipalIdeal (v : HeightOneSpectrum R) (c : Kˣ) : (FractionalIdeal R⁰ K)ˣ :=
  toPrincipalIdeal R K c * primeIdealUnit K v ^ (-(adicValuation K v (c : v.adicCompletion K)))

/-- The normalized principal ideal is the product of the principal ideal of `c` with the
`-v_𝔭(c)`-th power of the basis element `𝔭`. -/
theorem normalizedPrincipalIdeal_spec (v : HeightOneSpectrum R) (c : Kˣ) :
    normalizedPrincipalIdeal K v c =
      toPrincipalIdeal R K c *
        primeIdealUnit K v ^ (-(adicValuation K v (c : v.adicCompletion K))) := rfl

/-- The normalized principal ideal is multiplicative in the global unit. -/
theorem normalizedPrincipalIdeal_mul (v : HeightOneSpectrum R) (c d : Kˣ) :
    normalizedPrincipalIdeal K v (c * d) =
      normalizedPrincipalIdeal K v c * normalizedPrincipalIdeal K v d := by
  have h' : adicValuation K v ((c * d : Kˣ) : v.adicCompletion K) =
      adicValuation K v (c : v.adicCompletion K) + adicValuation K v (d : v.adicCompletion K) := by
    rw [adicValuation_coe, adicValuation_coe, adicValuation_coe, Units.val_mul, map_mul,
      WithZero.log_mul ((Valuation.ne_zero_iff (v.valuation K)).2 c.ne_zero) ((Valuation.ne_zero_iff (v.valuation K)).2 d.ne_zero), neg_add]
  unfold normalizedPrincipalIdeal
  rw [map_mul, h', neg_add, zpow_add]
  ac_rfl

end LocalData

end HeightOneSpectrum

end IsDedekindDomain

namespace NumberField

section Structure

variable (K L : Type u) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [FiniteDimensional K L] [IsAbelianGalois K L]

structure LocalArtinMap (𝔭 : HeightOneSpectrum (𝓞 K)) where

  artinMap : (FractionalIdeal (𝓞 K)⁰ K)ˣ →* Gal(L/K)

  toFun : (𝔭.adicCompletion K)ˣ →* Gal(L/K)

  toFun_spec : ∀ (a : (𝔭.adicCompletion K)ˣ) (c : Kˣ),
    artinMap (toPrincipalIdeal (𝓞 K) K c) = 1 →
    Valued.v ((c : 𝔭.adicCompletion K) / (a : 𝔭.adicCompletion K) - 1) < 1 →
    toFun a = (artinMap (𝔭.normalizedPrincipalIdeal K c))⁻¹
  /-- Every local unit admits a global unit `c` which is congruent to it modulo `1 + 𝔭̂` and whose
  principal ideal is killed by `φ_K^(L)`. -/
  exists_approx : ∀ a : (𝔭.adicCompletion K)ˣ, ∃ c : Kˣ,
    artinMap (toPrincipalIdeal (𝓞 K) K c) = 1 ∧
      Valued.v ((c : 𝔭.adicCompletion K) / (a : 𝔭.adicCompletion K) - 1) < 1

end Structure

section Api

variable {K L : Type u} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [FiniteDimensional K L] [IsAbelianGalois K L] {𝔭 : HeightOneSpectrum (𝓞 K)}

/-- Constructor for the Artin map interface: the two group homomorphisms together with the two
defining laws build a `LocalArtinMap`. -/
def LocalArtinMap.ofData (artinMap : (FractionalIdeal (𝓞 K)⁰ K)ˣ →* Gal(L/K))
    (toFun : (𝔭.adicCompletion K)ˣ →* Gal(L/K))
    (toFun_spec : ∀ (a : (𝔭.adicCompletion K)ˣ) (c : Kˣ),
      artinMap (toPrincipalIdeal (𝓞 K) K c) = 1 →
      Valued.v ((c : 𝔭.adicCompletion K) / (a : 𝔭.adicCompletion K) - 1) < 1 →
      toFun a = (artinMap (𝔭.normalizedPrincipalIdeal K c))⁻¹)
    (exists_approx : ∀ a : (𝔭.adicCompletion K)ˣ, ∃ c : Kˣ,
      artinMap (toPrincipalIdeal (𝓞 K) K c) = 1 ∧
        Valued.v ((c : 𝔭.adicCompletion K) / (a : 𝔭.adicCompletion K) - 1) < 1) :
    LocalArtinMap K L 𝔭 :=
  ⟨artinMap, toFun, toFun_spec, exists_approx⟩

/-- The two defining laws of the Artin map interface, exposed together. -/
theorem LocalArtinMap.spec (A : LocalArtinMap K L 𝔭) :
    (∀ (a : (𝔭.adicCompletion K)ˣ) (c : Kˣ),
        A.artinMap (toPrincipalIdeal (𝓞 K) K c) = 1 →
        Valued.v ((c : 𝔭.adicCompletion K) / (a : 𝔭.adicCompletion K) - 1) < 1 →
        A.toFun a = (A.artinMap (𝔭.normalizedPrincipalIdeal K c))⁻¹) ∧
      (∀ a : (𝔭.adicCompletion K)ˣ, ∃ c : Kˣ,
        A.artinMap (toPrincipalIdeal (𝓞 K) K c) = 1 ∧
          Valued.v ((c : 𝔭.adicCompletion K) / (a : 𝔭.adicCompletion K) - 1) < 1) :=
  ⟨A.toFun_spec,A.exists_approx⟩

def LocalArtinMap.frobenius (A : LocalArtinMap K L 𝔭) : Gal(L/K) :=
  A.artinMap (𝔭.primeIdealUnit K)

end Api

end NumberField
