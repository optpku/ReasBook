/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch16.Remark_16_63_Integer
public import NumberFields_Keune_2023.Ch16.Remark_16_63_Local
public import NumberFields_Keune_2023.Ch16.Remark_16_63_Lift
public import NumberFields_Keune_2023.Ch15.Proposition_15_29_AdicCount

@[expose] public noncomputable section
universe u
open scoped WithZero NumberField
open IsDedekindDomain
namespace NumberField.NFResiduePower
set_option backward.isDefEq.respectTransparency false
variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n] {ζ : K}

open Ramification IsLocalRing

set_option maxHeartbeats 2000000 in
/-- Combine the unit computation over the completion with the integral
representative of the power residue value. -/
lemma compare (p : HeightOneSpectrum (𝓞 K)) (E : Type u) [Field E]
    [ValuativeRel (p.adicCompletion K)] [IsNonarchimedeanLocalField (p.adicCompletion K)]
    [(Valued.v : Valuation (p.adicCompletion K) ℤᵐ⁰).Compatible]
    [Algebra (p.adicCompletion K) E] [FiniteDimensional (p.adicCompletion K) E]
    [IsAbelianGalois (p.adicCompletion K) E]
    (S : HilbertSymbol (p.adicCompletion K) E n)
    (ψ : (T : Type u) → [Field T] → [Algebra (p.adicCompletion K) T] →
      [FiniteDimensional (p.adicCompletion K) T] → [IsAbelianGalois (p.adicCompletion K) T] →
      (p.adicCompletion K)ˣ →* Gal(T/(p.adicCompletion K)))
    (hψ : LocalField.IsArtinFamily (p.adicCompletion K) ψ)
    (hS : ∀ x, S.artin x = ψ E x)
    (hζ : IsPrimitiveRoot ζ n) (α β : 𝓞 K)
    (hn : (n : 𝓞 K) ∉ p.asIdeal) (hα : α ∉ p.asIdeal)
    (a b : (p.adicCompletion K)ˣ)
    (ha : (a : p.adicCompletion K) = algebraMap (𝓞 K) (p.adicCompletion K) β)
    (hb : (b : p.adicCompletion K) = algebraMap (𝓞 K) (p.adicCompletion K) α)
    (s : rootsOfUnity n (𝓞 K))
    (hs : Ideal.Quotient.mk p.asIdeal ((s : (𝓞 K)ˣ) : 𝓞 K) =
      Ideal.Quotient.mk p.asIdeal α ^ ((p.asIdeal.absNorm - 1) / n)) :
    S.toFun a b = (algebraMap (p.adicCompletion K) E
      (algebraMap (𝓞 K) (p.adicCompletion K) ((s:(𝓞 K)ˣ):𝓞 K))) ^
        (-WithZero.log (p.intValuation β)).toNat := by
  let F := p.adicCompletion K
  let V : Valuation F ℤᵐ⁰ := Valued.v
  let O := p.adicCompletionIntegers K
  let d := (p.asIdeal.absNorm - 1) / n
  let f := algebraMap (𝓞 K) O
  let y : 𝓞 K := ((s:(𝓞 K)ˣ):𝓞 K)
  have hA : O = (ValuativeRel.valuation F).valuationSubring :=
    (Valuation.isEquiv_iff_valuationSubring _ _).mp
      (ValuativeRel.isEquiv V (ValuativeRel.valuation F))
  have hp : (n:ResidueField O) ≠ 0 := by
    intro he
    apply hn
    apply (reduce_zero p _).mp
    rw [map_natCast,map_natCast]
    exact he
  have hq : n*d + 1 = Nat.card (ResidueField O) := by
    have hc : Nat.card (ResidueField O) = p.asIdeal.absNorm := NFPowersGlobal.residue_card p
    have hneq : p.asIdeal.absNorm ≠ 0 := fun h => p.ne_bot (Ideal.absNorm_eq_zero_iff.mp h)
    unfold d
    rw [hc,Nat.mul_div_cancel' (index_dvd hζ p hn)]
    omega
  let B : O.unitGroup := ⟨b,by
    apply (Valuation.mem_unitGroup_iff F V b).mpr
    rw [hb]
    exact (completionIntegerValuation p α).trans (HeightOneSpectrum.intValuation_eq_one_iff.mpr hα)⟩
  let c := O.unitGroupMulEquiv.symm (Units.map f.toMonoidHom (s:(𝓞 K)ˣ))
  have hcval : ((c:Fˣ):F) = algebraMap (𝓞 K) F y := rfl
  have hc : ((c:Fˣ):F)^n = 1 := by
    have hpow : y^n = 1 := congrArg Units.val ((mem_rootsOfUnity n _).mp s.property)
    rw [hcval,← map_pow,hpow,map_one]
  have he : (O.unitGroupToResidueFieldUnits c : ResidueField O) =
      (O.unitGroupToResidueFieldUnits B : ResidueField O)^d := by
    have heq : (O.unitGroupMulEquiv B : O) = f α := Subtype.ext hb
    change residue O (f y) = residue O (O.unitGroupMulEquiv B : O) ^ d
    rw [heq]
    exact reduce_exponent p y α d hs
  exact LocalField.NFTame.symbol_of_residue hψ S hS O hA (NeZero.pos n)
    hp hq B c hc he a _ (integer_order p a β ha)

end NumberField.NFResiduePower
