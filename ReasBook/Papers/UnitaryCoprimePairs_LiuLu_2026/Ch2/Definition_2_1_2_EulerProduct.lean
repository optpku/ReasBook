/-
Authors: Yankun Wang
-/

module

public import UnitaryCoprimePairs_LiuLu_2026.Ch2.Definition_2_1_2_MultipleSeries
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

public section

/-!
# Prime-local factors and the Euler product of a multiple Dirichlet series

For a tuple function `f : (Fin r → ℕ) → ℂ` and exponents `s : Fin r → ℂ`, this
module owns the prime-power summand, the full and restricted local factors at a
prime `p`, and the infinite Euler product over `Nat.Prime`.  The restricted
factor carries the source condition `ν₁ + ⋯ + νᵣ ≥ 1` and is used to state
absolute convergence; the full factor is used in the Euler-product expansion.
-/

namespace MultiplicativeTuple

/-- The real absolute local summand
`|f (p^ν₁, …, p^νᵣ)| / p^(ν₁ Re s₁ + ⋯ + νᵣ Re sᵣ)`. -/
@[expose] public noncomputable def primePowerAbsSummand {r : ℕ} (f : (Fin r → ℕ) → ℂ)
    (s : Fin r → ℂ) (p : ℕ) (ν : Fin r → ℕ) : ℝ :=
  ‖f (fun i ↦ p ^ ν i)‖ / (p : ℝ) ^ coordExp s ν

/-- Value of `primePowerAbsSummand`. -/
public theorem primePowerAbsSummand_apply {r : ℕ} (f : (Fin r → ℕ) → ℂ) (s : Fin r → ℂ)
    (p : ℕ) (ν : Fin r → ℕ) :
    primePowerAbsSummand f s p ν = ‖f (fun i ↦ p ^ ν i)‖ / (p : ℝ) ^ coordExp s ν := rfl

/-- The summand `f (p^ν₁, …, p^νᵣ) / p^(ν₁ s₁ + ⋯ + νᵣ sᵣ)` at a prime `p`,
written as `f` at the prime-power tuple times the real factor `p^(-ν₁ Re s₁ - ⋯)`
and a unit complex factor of modulus one. -/
@[expose] public noncomputable def primePowerSummand {r : ℕ} (f : (Fin r → ℕ) → ℂ)
    (s : Fin r → ℂ) (p : ℕ) (ν : Fin r → ℕ) : ℂ :=
  f (fun i ↦ p ^ ν i) / ∏ i, ((p : ℂ) ^ (ν i : ℂ)) ^ (s i)

/-- Value of `primePowerSummand`. -/
public theorem primePowerSummand_apply {r : ℕ} (f : (Fin r → ℕ) → ℂ) (s : Fin r → ℂ)
    (p : ℕ) (ν : Fin r → ℕ) :
    primePowerSummand f s p ν =
      f (fun i ↦ p ^ ν i) / ∏ i, ((p : ℂ) ^ (ν i : ℂ)) ^ (s i) := rfl

/-- The norm identity is retained as an unproved helper statement. -/
public def NormPrimePowerSummandStatement (r : ℕ) : Prop :=
  ∀ (f : (Fin r → ℕ) → ℂ) (s : Fin r → ℂ) (p : ℕ), p.Prime →
    ∀ ν, ‖primePowerSummand f s p ν‖ = primePowerAbsSummand f s p ν

/-- The real absolute summand is nonnegative. -/
public theorem primePowerAbsSummand_nonneg {r : ℕ} (f : (Fin r → ℕ) → ℂ) (s : Fin r → ℂ)
    (p : ℕ) (ν : Fin r → ℕ) : 0 ≤ primePowerAbsSummand f s p ν := by
  exact div_nonneg (norm_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg p) _)

/-- The full local factor `∑_{ν} f (p^ν) / p^(ν ⋅ s)`, including the `ν = 0`
term. -/
@[expose] public noncomputable def localDirichletFactor {r : ℕ} (f : (Fin r → ℕ) → ℂ)
    (s : Fin r → ℂ) (p : ℕ) : ℂ :=
  ∑' ν, primePowerSummand f s p ν

/-- Value of `localDirichletFactor`. -/
public theorem localDirichletFactor_apply {r : ℕ} (f : (Fin r → ℕ) → ℂ) (s : Fin r → ℂ)
    (p : ℕ) : localDirichletFactor f s p = ∑' ν, primePowerSummand f s p ν := rfl

/-- The old cloud lemma omitted normalization and local convergence;
it was false even for the zero function. Those hypotheses are explicit here.
The proof is pending and no axiom is introduced. -/
public def LocalFactorSplitStatement (r : ℕ) : Prop :=
  ∀ (f : (Fin r → ℕ) → ℂ) (s : Fin r → ℂ) (p : ℕ),
    f (tupleOne r) = 1 → Summable (primePowerSummand f s p) →
    localDirichletFactor f s p =
      1 + ∑' ν, if (∑ i, ν i) = 0 then 0 else primePowerSummand f s p ν

/-- The restricted local factor `∑_{ν₁ + ⋯ + νᵣ ≥ 1} f (p^ν) / p^(ν ⋅ s)`, i.e.
the full local factor with the `ν = 0` fibre deleted. -/
@[expose] public noncomputable def restrictedLocalDirichletFactor {r : ℕ} (f : (Fin r → ℕ) → ℂ)
    (s : Fin r → ℂ) (p : ℕ) : ℂ :=
  ∑' ν, if (∑ i, ν i) = 0 then 0 else primePowerSummand f s p ν

/-- Value of `restrictedLocalDirichletFactor`. -/
public theorem restrictedLocalDirichletFactor_apply {r : ℕ} (f : (Fin r → ℕ) → ℂ)
    (s : Fin r → ℂ) (p : ℕ) :
    restrictedLocalDirichletFactor f s p =
      ∑' ν, if (∑ i, ν i) = 0 then 0 else primePowerSummand f s p ν := rfl

/-- The real restricted local factor appearing in the source's absolute
convergence display. -/
@[expose] public noncomputable def restrictedLocalAbsFactor {r : ℕ} (f : (Fin r → ℕ) → ℂ)
    (s : Fin r → ℂ) (p : ℕ) : ℝ :=
  ∑' ν, if (∑ i, ν i) = 0 then 0 else primePowerAbsSummand f s p ν

/-- Value of `restrictedLocalAbsFactor`. -/
public theorem restrictedLocalAbsFactor_apply {r : ℕ} (f : (Fin r → ℕ) → ℂ)
    (s : Fin r → ℂ) (p : ℕ) :
    restrictedLocalAbsFactor f s p =
      ∑' ν, if (∑ i, ν i) = 0 then 0 else primePowerAbsSummand f s p ν := rfl

/-- The real local factor `1 + ∑_{ν ∑ νᵢ ≥ 1} |f (p^ν)| / p^(ν ⋅ Re s)` used in the standard absolute-convergence criterion.
The literal source display omits this leading 1 and is tracked separately. -/
@[expose] public noncomputable def localAbsFactor {r : ℕ} (f : (Fin r → ℕ) → ℂ)
    (s : Fin r → ℂ) (p : ℕ) : ℝ :=
  1 + restrictedLocalAbsFactor f s p

/-- Value of `localAbsFactor`. -/
public theorem localAbsFactor_apply {r : ℕ} (f : (Fin r → ℕ) → ℂ) (s : Fin r → ℂ) (p : ℕ) :
    localAbsFactor f s p = 1 + restrictedLocalAbsFactor f s p := rfl

/-- The unrestricted Euler product `∏_p ∑_ν f (p^ν) / p^(ν ⋅ s)` over primes. -/
@[expose] public noncomputable def eulerProduct {r : ℕ} (f : (Fin r → ℕ) → ℂ)
    (s : Fin r → ℂ) : ℂ :=
  ∏' p : {p : ℕ // p.Prime}, localDirichletFactor f s p

/-- Value of `eulerProduct`. -/
public theorem eulerProduct_apply {r : ℕ} (f : (Fin r → ℕ) → ℂ) (s : Fin r → ℂ) :
    eulerProduct f s = ∏' p : {p : ℕ // p.Prime}, localDirichletFactor f s p := rfl

end MultiplicativeTuple
