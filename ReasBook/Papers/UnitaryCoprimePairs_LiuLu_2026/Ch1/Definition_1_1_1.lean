/-
Authors: Yankun Wang
-/

module

public import UnitaryCoprimePairs_LiuLu_2026.Ch1.Definition_1_1_1_GcdPairCount
public import UnitaryCoprimePairs_LiuLu_2026.Ch1.Definition_1_1_1_UniformModel
public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.Probability.Moments.Variance

@[expose] public section

open MeasureTheory ProbabilityTheory

/-!
# Coprime-pair counts for a random integer family

Definition 1.1.1 introduces, for `m, n ≥ 2` and a fixed `1 ≤ l ≤ n`, independent random
variables `X_1, …, X_m` uniform on `{1, …, n}`, the variable
`Y^{(l)}_{m,n} = ∑_{1 ≤ i ≠ j ≤ m} 1_{gcd (X_i, X_j) = l}`, and its normalized version
`U^{(l)}_{m,n} = (Y^{(l)}_{m,n} - 𝔼[Y^{(l)}_{m,n}]) / √(𝕍[Y^{(l)}_{m,n}])`.

The joint law of the source variables is `uniformIntegerLaw m n` on the sample space
`uniformIntegerSampleSpace m n`, and the coordinates are the coordinate projections. The
deterministic count is `gcdPairCount` (with `coprimePairCount` its `l = 1` case). Centering and
normalization use Mathlib's Bochner integral and totalized `ProbabilityTheory.variance`.
-/

/-- The centered count `Y - 𝔼[Y]` at `ω`, for a random integer family `X` under a probability
measure `P` on `Ω`, where `Y ω = gcdPairCount l (fun i ↦ X i ω)`. -/
noncomputable def centeredGcdPairCount [MeasurableSpace Ω] {m : ℕ} (l : ℕ)
    (X : Fin m → Ω → ℕ) (P : Measure Ω) : Ω → ℝ :=
  fun ω ↦ ((gcdPairCount l fun i ↦ X i ω : ℕ) : ℝ) -
    ∫ ω', ((gcdPairCount l fun i ↦ X i ω' : ℕ) : ℝ) ∂P

/-- The normalized statistic `U = (Y - 𝔼[Y]) / √(𝕍[Y])` for a random integer family `X` under a
measure `P` on `Ω`, where `Y ω = gcdPairCount l (fun i ↦ X i ω)`, the expectation is the Bochner
integral against `P`, and the variance is Mathlib's totalized `ProbabilityTheory.variance`. The
source hypotheses `m, n ≥ 2` and `1 ≤ l ≤ n` belong to the source-specialized statements in this
file, not to this generic owner. -/
noncomputable def normalizedGcdPairCount [MeasurableSpace Ω] {m : ℕ} (l : ℕ)
    (X : Fin m → Ω → ℕ) (P : Measure Ω) : Ω → ℝ :=
  fun ω ↦ centeredGcdPairCount l X P ω /
    Real.sqrt (variance (fun ω' ↦ ((gcdPairCount l fun i ↦ X i ω' : ℕ) : ℝ)) P)

/-- The centered count `(Y - 𝔼[Y])` at `ω` is `Y ω` minus the Bochner integral of `Y` against
`P`, with `Y ω = gcdPairCount l (fun i ↦ X i ω)`. -/
theorem centeredGcdPairCount_apply [MeasurableSpace Ω] {m : ℕ} (l : ℕ)
    (X : Fin m → Ω → ℕ) (P : Measure Ω) (ω : Ω) :
    centeredGcdPairCount l X P ω =
      ((gcdPairCount l fun i ↦ X i ω : ℕ) : ℝ) -
        ∫ ω', ((gcdPairCount l fun i ↦ X i ω' : ℕ) : ℝ) ∂P :=
  rfl

/-- The normalized variable `U^{(l)}_{m,n}` is `(Y - 𝔼[Y]) / √(𝕍[Y])` with
`Y = gcdPairCount l (fun i ↦ X i ω)`, `𝔼[Y]` the Bochner integral of `Y` against `P`, and
`𝕍[Y]` the Mathlib totalized variance. -/
theorem normalizedGcdPairCount_apply [MeasurableSpace Ω] {m : ℕ} (l : ℕ)
    (X : Fin m → Ω → ℕ) (P : Measure Ω) :
    normalizedGcdPairCount l X P = fun ω ↦
      ((((gcdPairCount l fun i ↦ X i ω : ℕ) : ℝ) -
          ∫ ω', ((gcdPairCount l fun i ↦ X i ω' : ℕ) : ℝ) ∂P) /
        Real.sqrt (variance (fun ω' ↦ ((gcdPairCount l fun i ↦ X i ω' : ℕ) : ℝ)) P)) :=
  rfl

/-- Definition 1.1.1 (1): for `m, n ≥ 2` and a fixed integer `1 ≤ l ≤ n`, the source variable
`Y^{(l)}_{m,n} = ∑_{1 ≤ i ≠ j ≤ m} 1_{gcd (X_i, X_j) = l}` on the uniform model, evaluated at
`x : Fin m → ℕ`, is `gcdPairCount l x`, i.e. the indicator sum over the ordered distinct index
pairs of the events `gcd (x_i, x_j) = l`. -/
theorem gcdPairCount_uniform_model_apply {m n l : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n)
    (hl : 1 ≤ l) (hln : l ≤ n) (x : Fin m → ℕ) :
    gcdPairCount l x = ∑ p ∈ distinctIndexPairs m,
      if Nat.gcd (x p.1) (x p.2) = l then 1 else 0 :=
  gcdPairCount_apply l x

/-- Definition 1.1.1 (2): for `m, n ≥ 2` and a fixed integer `1 ≤ l ≤ n`, the normalized source
variable
`U^{(l)}_{m,n} = (Y^{(l)}_{m,n} - 𝔼[Y^{(l)}_{m,n}]) / √(𝕍[Y^{(l)}_{m,n}])` applied to the
coordinate family `X i x = x i` of the uniform model is `(Y - 𝔼[Y]) / √(𝕍[Y])` with
`Y x = gcdPairCount l x`, the expectation the Bochner integral against `uniformIntegerLaw m n`,
and the variance Mathlib's totalized `ProbabilityTheory.variance`. The coordinates of that model
are independent and uniform on `{1, …, n}`, as exposed by `hasLaw_coord_uniformIntegerLaw` and
`iIndepFun_coord_uniformIntegerLaw`. -/
theorem normalizedGcdPairCount_uniform_model_apply {m n l : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n)
    (hl : 1 ≤ l) (hln : l ≤ n) (x : Fin m → ℕ) :
    normalizedGcdPairCount l (fun i x ↦ x i) (uniformIntegerLaw m n) x =
      (((gcdPairCount l x : ℕ) : ℝ) -
          ∫ x', ((gcdPairCount l x' : ℕ) : ℝ) ∂(uniformIntegerLaw m n)) /
        Real.sqrt (variance (fun x' ↦ ((gcdPairCount l x' : ℕ) : ℝ)) (uniformIntegerLaw m n)) :=
  rfl
end
